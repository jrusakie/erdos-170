import Lean
import Lean.Replay

-- Independent inventory and adversarial probes for the direct proof.
-- Replay itself uses Lean.Replay from the pinned 4.36 distribution.
open Lean

namespace Audit170
abbrev Table := Std.HashMap Name ConstantInfo
abbrev Edges := Array (String × Name)

def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "postulate"

def allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]

def check (ci : ConstantInfo) : IO Unit := do
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe dependency {ci.name}"
  if ci.isAxiom && !allowed.contains ci.name then
    throw <| IO.userError s!"disallowed postulate {ci.name}"

def direct (tag : String) (e : Expr) : IO Edges := do
  let mut out := e.getUsedConstants.map (tag, ·)
  if (e.find? (fun x => x.isProj || x.isLit)).isSome then
    let extra ← IO.mkRef ({} : NameSet)
    e.forEach fun
      | .proj n _ _ => extra.modify (·.insert n)
      | .lit (.natVal _) => extra.modify (·.insert `Nat)
      | .lit (.strVal _) => extra.modify fun s =>
        #[`String,`String.ofList,`Char.ofNat,`List.cons,`List.nil].foldl (·.insert ·) s
      | _ => pure ()
    for n in (← extra.get) do out := out.push (tag++"-primitive", n)
  return out

def edges (c : ConstantInfo) : IO Edges := do
  let mut out ← direct "type" c.type
  if let some v := c.value? (allowOpaque := true) then out := out ++ (← direct "value" v)
  match c with
  | .inductInfo i =>
    out := out ++ i.ctors.toArray.map ("constructor", ·) ++ i.all.toArray.map ("group", ·)
    out := out.push ("recursor",mkRecName i.name)
  | .ctorInfo i => out := out.push ("inductive",i.induct)
  | .recInfo i =>
    out := out ++ i.all.toArray.map ("group", ·)
    for r in i.rules do
      out := out.push ("rule-constructor",r.ctor) ++ (← direct "rule" r.rhs)
  | .quotInfo _ =>
    out := out ++ #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq].map ("quotient", ·)
  | _ => pure ()
  return out

def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"missing declaration {n}"
  return c

def inputs (env : Environment) (spec out : System.FilePath) :
    IO (Array Name × Array Name) := do
  let modules := (← IO.FS.lines (spec / "modules.txt")).map fun s => (Syntax.decodeNameLit ("`" ++ s)).get!
  let mut localNames := #[]
  let mut excluded := 0
  let mut seen : NameSet := {}
  let mut roots := #[]
  if modules.isEmpty || modules.toList.eraseDups.length != modules.size then
    throw <| IO.userError "empty or duplicate module inventory"
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throw <| IO.userError s!"missing module {m}"
    let data := env.header.moduleData[i]!
    let mut count := 0
    for ci in data.constants do
      if ci.isPartial || ci.isUnsafe then
        if !ci.name.toString.endsWith "_unsafe_rec" then
          throw <| IO.userError s!"unrecognized nonlogical constant {ci.name}"
        IO.println s!"EXCLUDED {ci.name}"
        excluded := excluded + 1
        continue
      if ci.isAxiom then throw <| IO.userError s!"local axiom {ci.name}"
      if !seen.contains ci.name then
        seen := seen.insert ci.name
        localNames := localNames.push ci.name
        count := count + 1
    IO.println s!"MODULE {m} {count}"
  for line in (← IO.FS.lines (spec / "roots.tsv")) do
    let [k,word] := line.splitOn "\t" | throw <| IO.userError s!"broken root row {line}"
    let n := word.toName
    let ci ← get env n
    unless kind ci == k && seen.contains n && !roots.contains n do
      throw <| IO.userError s!"bad root {n}"
    if n == `Erdos170.erdos170 then
      if ci.type.isForall || !ci.levelParams.isEmpty then
        throw <| IO.userError "new parameters in the main theorem"
    IO.println s!"ROOT {k} {n}"
    roots := roots.push n
  for n in #[`Erdos170.erdos170,
             `Erdos170.erdos170.answer,
             `Erdos170.mem_exact,
             `Erdos170.erdos170.explicit,
             `Erdos170.erdos170.existing_bounds,
             `Erdos170.erdos170.rationals,
             `Erdos170.erdos170.effective,
             `Short170.convergence,
             `Short170.rational_infimum,
             `Short170.prime_scale,
             `AutocorrRulers.Tower.erdos_170_autocorrelation_bound,
             `Erdos170.finite_floor] do
    unless roots.contains n do throw <| IO.userError s!"absent required root {n}"
  IO.FS.writeFile (out / "local.txt") (String.join (localNames.toList.map fun n => s!"{n}\n"))
  IO.println s!"INVENTORY {modules.size} {localNames.size} {roots.size} {excluded}"
  return (roots, localNames)

def graph (env : Environment) (out : System.FilePath) (localNames : Array Name) :
    IO Table := do
  let nodes ← IO.FS.Handle.mk (out / "nodes.tsv") .write
  let arcs ← IO.FS.Handle.mk (out / "edges.tsv") .write
  let mut todo := localNames.toList
  let mut seen : Table := {}
  let mut ax : NameSet := {}
  let mut count := 0
  let mods := env.header.moduleNames
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let c ← get env n
    check c
    if c.isAxiom then ax := ax.insert n
    let modName ← match env.getModuleIdxFor? n with
      | some idx => pure mods[idx]!
      | none => if n == `Audit170.indirect then pure `Negative
                else throw <| IO.userError s!"no module for {n}"
    nodes.putStrLn s!"{n}\t{modName}\t{kind c}"
    seen := seen.insert n c
    if seen.size % 10000 == 0 then IO.println s!"VISITED {seen.size}"
    for (role,m) in (← edges c) do
      arcs.putStrLn s!"{n}\t{role}\t{m}"
      count := count+1
      todo := m :: todo
  arcs.flush
  nodes.flush
  for n in allowed do unless ax.contains n do throw <| IO.userError s!"expected axiom absent {n}"
  IO.println s!"GRAPH {seen.size} {count} {ax.toList}"
  return seen

/-- Use the 4.36 kernel API. As in LeanChecker.checkExport, the sole
submission of Quot regenerates all four primitives. -/
def fresh (cs : Table) : IO Kernel.Environment := do
  let empty ← mkEmptyEnvironment 0
  let singles := [`Quot.mk, `Quot.lift, `Quot.ind]
  let kernel ← empty.toKernelEnv.replay (singles.foldl (init := cs) (·.erase ·))
  let env := kernel
  unless env.header.trustLevel == 0 && env.header.modules.isEmpty do
    throw <| IO.userError "unexpected trusted environment"
  for (n,c) in cs do
    let some t := env.find? n | throw <| IO.userError s!"not regenerated {n}"
    unless t.type == c.type && kind t == kind c && t.levelParams == c.levelParams &&
        t.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
      throw <| IO.userError s!"changed declaration {n}"
  IO.println s!"REGENERATED {cs.size} TRUST 0 IMPORTS 0"
  return env

def control (env : Kernel.Environment) : IO Unit := do
  let some (.thmInfo th) := env.find? `Erdos170.erdos170
    | throw <| IO.userError "missing positive control"
  let n := `Audit170.probe
  let copy := { th with name := n, all := [n] }
  let .ok _ := env.addDeclCore 0 0 (.thmDecl copy) (cancelTk? := none)
    | throw <| IO.userError "valid control rejected"
  IO.println "POSITIVE theorem"
  for (tag,altered) in [("type", {copy with type := mkConst `False}),
                        ("proof",{copy with value := mkConst `True.intro})] do
    match env.addDeclCore 0 0 (.thmDecl altered) (cancelTk? := none) with
    | .error (.declTypeMismatch ..) => IO.println s!"REJECTED {tag} declTypeMismatch"
    | _ => throw <| IO.userError s!"expected declaration type mismatch for {tag}"

def execute (spec out : System.FilePath) (mode : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Short170}] {}
  if mode == "missing" then
    let _ ← get env `Erdos170.erdos170.intentionallyMissing
    throw <| IO.userError "negative control unexpectedly passed"
  if mode == "taint" then
    let freshName := `Audit170.untrusted
    let .ok bad := env.addDeclCore 0 0 (.axiomDecl {
      name := freshName, levelParams := [], type := mkConst `True, isUnsafe := false
    }) (cancelTk? := none) | throw <| IO.userError "malformed fixture"
    let .ok bad := bad.addDeclCore 0 0 (.thmDecl {
      name := `Audit170.indirect, levelParams := [], type := mkConst `True, value := mkConst freshName
    }) (cancelTk? := none) | throw <| IO.userError "malformed child"
    let _ ← graph bad out #[`Audit170.indirect]
    throw <| IO.userError "forbidden dependency accepted"
  let (roots, localNames) ← inputs env spec out
  if mode == "list" then return
  let cs ← graph env out localNames
  if mode == "graph" then return
  if mode != "replay" then throw <| IO.userError "unknown mode"
  (← IO.getStdout).flush
  let regenerated ← fresh cs
  for n in roots do
    let some d := regenerated.find? n | throw <| IO.userError s!"lost theorem {n}"
    IO.println s!"REPLAYED {kind d} {n}"
  control regenerated
  IO.println s!"AUDIT PASS {roots.size} {localNames.size} {cs.size}"
end Audit170

def main (args : List String) : IO Unit := do
  let [spec,out,mode] := args | throw <| IO.userError "usage: Replay.lean SPEC OUT MODE"
  Audit170.execute spec out mode
