import Lean
/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
-- Adapted from Lean 4.24.0 Lean/Replay.lean for this checker.
-- Use the kernel directly. The elaborator's per-module table cannot
-- represent colliding normalized private names across imported modules.
-- Reject unsafe and partial dependencies before calling this procedure.
-- Submit the quotient package separately, exactly once.
namespace Lean.RulerKernel

namespace Replay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
def addDecl (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throwKernelException ex

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info =>
        addDecl (Declaration.defnDecl   info)
      | .thmInfo    info =>
        addDecl (Declaration.thmDecl    info)
      | .axiomInfo  info =>
        addDecl (Declaration.axiomDecl  info)
      | .opaqueInfo info =>
        addDecl (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
            pure ((← read).newConstants[n]!))
        -- Make sure we are really finished with the constructors.
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl (Declaration.inductDecl lparams nparams types false)
      -- We postpone checking constructors,
      -- and at the end make sure they are identical
      -- to the constructors generated when we replay the inductives.
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      -- Similarly we postpone checking recursors.
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        throw <| IO.userError "unexpected quotient"
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

end Replay

open Replay

/--
"Replay" some constants into an `Environment`, sending them to the kernel for checking.

Throws a `IO.userError` if the kernel rejects a constant,
or if there are malformed recursors or constructors for inductive types.
-/
def replay (newConstants : Std.HashMap Name ConstantInfo) (env : Kernel.Environment) : IO Kernel.Environment := do
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe {n}"
    remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants }) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end Lean.RulerKernel


/-!
Independent command-line audit for Lean 4.24.0, outside all mathematical imports.
The graph and control strategy build on the 1167 project's audit approach.
All constants of all listed modules are inspected. The transitive closure
includes projection labels, constructor types, recursor rules and literals.
-/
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
        #[`String,`String.mk,`Char.ofNat,`List.cons,`List.nil].foldl (·.insert ·) s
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
  let modules := (← IO.FS.lines (spec / "modules.txt")).map (·.toName)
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
  for n in #[`Erdos170.erdos170,`Erdos170.erdos170.answer,`Erdos170.minimum_eq,
             `Erdos170.erdos170.effective,`Erdos170.erdos170.explicit,
             `Erdos170.erdos170.existing_bounds,`SparseRulers.PolynomialFormula.ruler_minimum_exact,
             `SparseRulers.feasible_to_rulers,`Ruler170.Unrestricted.exclusion] do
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

/-- Environment.replay of Lean 4.24 handles .quotInfo by issuing .quotDecl
for each such record. Submit it once after Eq, as in the actual prelude.
Check the primitives generated by the kernel just like all other records. -/
def fresh (cs : Table) : IO Kernel.Environment := do
  let empty ← mkEmptyEnvironment 0
  let eq ← RulerKernel.replay (cs.filter fun n _ => [`Eq,`Eq.refl,`Eq.rec].contains n) empty.toKernelEnv
  let .ok prim := eq.addDeclCore 0 .quotDecl (cancelTk? := none)
    | throw <| IO.userError "quotient primitive rejected"
  let kernel ← RulerKernel.replay (cs.filter fun n _ => (prim.find? n).isNone) prim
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
  let .ok _ := env.addDeclCore 0 (.thmDecl copy) (cancelTk? := none)
    | throw <| IO.userError "valid control rejected"
  IO.println "POSITIVE theorem"
  for (tag,altered) in [("type", {copy with type := mkConst `False}),
                        ("proof",{copy with value := mkConst `True.intro})] do
    match env.addDeclCore 0 (.thmDecl altered) (cancelTk? := none) with
    | .error (.declTypeMismatch ..) => IO.println s!"REJECTED {tag} declTypeMismatch"
    | _ => throw <| IO.userError s!"expected declaration type mismatch for {tag}"

def execute (spec out : System.FilePath) (mode : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Ruler170}] {}
  if mode == "missing" then
    let _ ← get env `Erdos170.erdos170.intentionallyMissing
    throw <| IO.userError "negative control unexpectedly passed"
  if mode == "taint" then
    let freshName := `Audit170.untrusted
    let .ok bad := env.addDeclCore 0 (.axiomDecl {
      name := freshName, levelParams := [], type := mkConst `True, isUnsafe := false
    }) (cancelTk? := none) | throw <| IO.userError "malformed fixture"
    let .ok bad := bad.addDeclCore 0 (.thmDecl {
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
