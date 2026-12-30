import Lean
import Lean.Replay

/-!
Inventory, dependency graph and kernel replay, outside all mathematical imports.

usage, from the package root after `lake build`:
  lake env lean --run checks/Audit.lean MODE SPEC OUT

SPEC holds `modules.txt` (the modules of this package) and `expected.tsv`
(kind and name of each expected declaration). OUT is an existing directory.

MODE `graph`   lists every declaration of every module in `modules.txt`, follows
               all references down to the axioms and writes `local.txt`,
               `nodes.tsv` and `edges.tsv`.
MODE `replay`  does the same without the files and then sends the whole closure
               to a new kernel environment with trust level 0 and no imports. It
               compares the result with the original, constant by constant, and
               submits altered copies of the ten selected theorems.

Every failure is an uncaught exception with exit code 1. The replay function is
`Lean.Kernel.Environment.replay` of the pinned toolchain. This program is not
`leanchecker`, which is run separately.
-/
open Lean

namespace Audit170
abbrev Table := Std.HashMap Name ConstantInfo
abbrev Edges := Array (String × Name)

/-- No parameters or hypotheses are permitted in these five statements. -/
def unconditional : Array Name :=
  #[`Erdos170.erdos170, `Erdos170.erdos170.minimum, `Erdos170.erdos170.prefix,
    `Erdos170.erdos170.quintic, `Ruler170.Balanced.seven]
/-- The five additional statements are conditional. See Show.lean for their types. -/
def mainTheorems : Array Name := unconditional ++
  #[`Erdos170.erdos170.analytic_value, `Erdos170.erdos170.series_by_equations,
    `Erdos170.erdos170.regroup, `Erdos170.erdos170.read327, `Erdos170.erdos170.frequent]
/-- Exhaustive names of compiler implementations. None may occur in the
logical closure, where the independent test for unsafe dependencies applies. -/
def generated : Array String :=
  #["Ruler170.Assembly.covered._unsafe_rec",
    "Ruler170.Bernstein.Kind.ctorIdx._impl",
    "Ruler170.Bernstein.atZero._unsafe_rec",
    "Ruler170.Bernstein.rounded._unsafe_rec",
    "Ruler170.Packed.ok._unsafe_rec",
    "Ruler170.Packed.pairOK._unsafe_rec",
    "Ruler170.Packed.rev._unsafe_rec",
    "Ruler170.Rate.centre._unsafe_rec",
    "Ruler170.Regroup.state._unsafe_rec",
    "Ruler170.Stationary.Mesh.Side.ctorIdx._impl",
    "Ruler170.Stationary.Series.grow._unsafe_rec"]
def rootModule : Name := `Erdos170
def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

def fail {α : Type} (message : String) : IO α := throw <| IO.userError message

def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"

def get (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | fail s!"missing declaration {n}"
  return c

/-- Constants used by an expression, with those implied by projections and literals. -/
def direct (tag : String) (e : Expr) : IO Edges := do
  let mut out := e.getUsedConstants.map (tag, ·)
  if (e.find? (fun x => x.isProj || x.isLit)).isSome then
    let extra ← IO.mkRef ({} : NameSet)
    e.forEach fun
      | .proj n _ _ => extra.modify (·.insert n)
      | .lit (.natVal _) => extra.modify (·.insert `Nat)
      | .lit (.strVal _) => extra.modify fun s =>
        #[`String, `String.ofList, `Char.ofNat, `List.cons, `List.nil].foldl (·.insert ·) s
      | _ => pure ()
    for n in (← extra.get) do out := out.push (tag ++ "-primitive", n)
  return out

def edges (c : ConstantInfo) : IO Edges := do
  let mut out ← direct "type" c.type
  if let some v := c.value? (allowOpaque := true) then out := out ++ (← direct "value" v)
  match c with
  | .inductInfo i =>
    out := out ++ i.ctors.toArray.map ("constructor", ·) ++ i.all.toArray.map ("group", ·)
    out := out.push ("recursor", mkRecName i.name)
  | .ctorInfo i => out := out.push ("inductive", i.induct)
  | .recInfo i =>
    out := out ++ i.all.toArray.map ("group", ·)
    for r in i.rules do
      out := out.push ("rule-constructor", r.ctor) ++ (← direct "rule" r.rhs)
  | .quotInfo _ =>
    out := out ++ #[`Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq].map ("quotient", ·)
  | _ => pure ()
  return out

/-- All declarations of all listed modules, and the expected names among them. -/
def inventory (env : Environment) (spec : System.FilePath) : IO (Array Name × Array Name) := do
  let modules := (← IO.FS.lines (spec / "modules.txt")).map (·.toName)
  if modules.isEmpty || modules.toList.eraseDups.length != modules.size then
    fail "empty or repeated module inventory"
  let mut localNames := #[]
  let mut seen : NameSet := {}
  let mut excluded := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | fail s!"missing module {m}"
    let mut count := 0
    for ci in env.header.moduleData[i]!.constants do
      if ci.isPartial || ci.isUnsafe then
        -- Recursion and constructor index helpers generated by the compiler.
        unless generated.contains ci.name.toString do
          fail s!"unrecognized nonlogical constant {ci.name}"
        IO.println s!"EXCLUDED {ci.name}"
        if excluded.contains ci.name then fail s!"duplicate implementation helper {ci.name}"
        excluded := excluded.push ci.name
        continue
      if ci.isAxiom then fail s!"local axiom {ci.name}"
      if !seen.contains ci.name then
        seen := seen.insert ci.name
        localNames := localNames.push ci.name
        count := count + 1
    IO.println s!"MODULE {m} {count}"
  if excluded.size != generated.size then fail s!"expected {generated.size} implementation helpers, saw {excluded.size}"
  -- No module of the project may be loaded without being listed.
  for m in env.header.moduleNames do
    if #[`Erdos170, `Ruler170, `SparseRulers].contains m.getRoot && !modules.contains m then
      fail s!"unlisted module {m}"
  let mut roots := #[]
  for line in (← IO.FS.lines (spec / "expected.tsv")) do
    let [k, word] := line.splitOn "\t" | fail s!"broken row {line}"
    let n := word.toName
    let ci ← get env n
    unless kind ci == k do fail s!"{n} is {kind ci}, expected {k}"
    unless seen.contains n do fail s!"{n} is not declared in this package"
    if roots.contains n then fail s!"repeated row {n}"
    roots := roots.push n
  for n in mainTheorems do
    unless roots.contains n do fail s!"main theorem not expected {n}"
    let ci ← get env n
    if unconditional.contains n then
      if ci.type.isForall || !ci.levelParams.isEmpty then fail s!"new parameters in {n}"
    else
      unless ci.type.isForall do fail s!"missing analytic parameters in {n}"
  IO.println s!"INVENTORY {modules.size} modules {localNames.size} declarations {roots.size} expected {excluded.size} excluded"
  return (roots, localNames)

/-- Transitive closure of the package. Rejects unsafe constants and other axioms. -/
def closure (env : Environment) (localNames : Array Name) (out? : Option System.FilePath) :
    IO Table := do
  let files? ← out?.mapM fun out => do
    IO.FS.writeFile (out / "local.txt") (String.join (localNames.toList.map fun n => s!"{n}\n"))
    pure (← IO.FS.Handle.mk (out / "nodes.tsv") .write, ← IO.FS.Handle.mk (out / "edges.tsv") .write)
  let mut todo := localNames.toList
  let mut seen : Table := {}
  let mut axioms : NameSet := {}
  let mut count := 0
  let mods := env.header.moduleNames
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let c ← get env n
    if c.isUnsafe || c.isPartial then fail s!"unsafe dependency {n}"
    if c.isAxiom then
      unless allowed.contains n do fail s!"disallowed axiom {n}"
      axioms := axioms.insert n
    let some idx := env.getModuleIdxFor? n | fail s!"no module for {n}"
    seen := seen.insert n c
    let next ← edges c
    if let some (nodes, arcs) := files? then
      nodes.putStrLn s!"{n}\t{mods[idx]!}\t{kind c}"
      for (role, m) in next do arcs.putStrLn s!"{n}\t{role}\t{m}"
    count := count + next.size
    for (_, m) in next do todo := m :: todo
  if let some (nodes, arcs) := files? then
    nodes.flush
    arcs.flush
  IO.println s!"CLOSURE {seen.size} declarations {count} references axioms {axioms.toList}"
  return seen

/-- Replay into an empty environment. The declaration of `Quot` generates its three
companions, so these are left out of the input and compared afterwards. -/
def fresh (cs : Table) : IO Kernel.Environment := do
  let empty ← mkEmptyEnvironment 0
  let companions := [`Quot.mk, `Quot.lift, `Quot.ind]
  let env ← empty.toKernelEnv.replay (companions.foldl (init := cs) (·.erase ·))
  unless env.header.trustLevel == 0 && env.header.modules.isEmpty do
    fail "the new environment has a trust level or imports"
  for (n, c) in cs do
    let some t := env.find? n | fail s!"not regenerated {n}"
    unless t.type == c.type && kind t == kind c && t.levelParams == c.levelParams &&
        t.value? (allowOpaque := true) == c.value? (allowOpaque := true) do
      fail s!"changed declaration {n}"
  IO.println s!"REGENERATED {cs.size} TRUST 0 IMPORTS 0"
  return env

/-- The kernel accepts an exact copy of a theorem under a new name, and rejects the
copy whose type is `False` and the copy whose proof is `True.intro`. -/
def control (env : Kernel.Environment) (theoremName : Name) : IO Unit := do
  let some (.thmInfo th) := env.find? theoremName | fail s!"lost theorem {theoremName}"
  let n := `Audit170.probe
  let copy := { th with name := n, all := [n] }
  let .ok _ := env.addDeclCore 0 0 (.thmDecl copy) (cancelTk? := none)
    | fail s!"exact copy rejected {theoremName}"
  IO.println s!"CONTROL {theoremName} exact copy accepted"
  for (tag, altered) in [("type", { copy with type := mkConst `False }),
                         ("proof", { copy with value := mkConst `True.intro })] do
    match env.addDeclCore 0 0 (.thmDecl altered) (cancelTk? := none) with
    | .error (.declTypeMismatch ..) =>
      IO.println s!"CONTROL {theoremName} altered {tag} rejected declTypeMismatch"
    | .error _ => fail s!"altered {tag} rejected for another reason {theoremName}"
    | .ok _ => fail s!"altered {tag} accepted {theoremName}"

def execute (mode : String) (spec out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := rootModule}] {}
  let (roots, localNames) ← inventory env spec
  match mode with
  | "graph" =>
    let cs ← closure env localNames (some out)
    IO.println s!"GRAPH PASS {roots.size} {localNames.size} {cs.size}"
  | "replay" =>
    let cs ← closure env localNames none
    (← IO.getStdout).flush
    let regenerated ← fresh cs
    for n in roots do
      let some d := regenerated.find? n | fail s!"lost declaration {n}"
      IO.println s!"REPLAYED {kind d} {n}"
    for n in mainTheorems do control regenerated n
    IO.println s!"REPLAY PASS {roots.size} {localNames.size} {cs.size}"
  | _ => fail s!"unknown mode {mode}"
end Audit170

def main (args : List String) : IO Unit := do
  let [mode, spec, out] := args
    | throw <| IO.userError "usage: lean --run checks/Audit.lean graph|replay SPEC OUT"
  Audit170.execute mode spec out
