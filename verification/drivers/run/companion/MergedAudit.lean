import Lean

/- Inspect the ordinary private import of the exact root, with the same options
   as LeanChecker and the term graph.  Only metadata and duplicate copies are
   compared here. This program does not recheck or reconstruct a proof. -/
open Lean
namespace MergedAudit

def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "ind"

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def compareCopy (n : Name) (i : Nat) (c : ConstantInfo) (env : Environment) : IO Unit := do
  let some owner := env.getModuleIdxFor? n | fail s!"absent owner {n}"
  let some w := env.find? n | fail s!"absent body {n}"
  let sig := c.type == w.type && c.levelParams == w.levelParams
  let group := match c, w with
    | .thmInfo a, .thmInfo b => a.all == b.all
    | _, _ => false
  let equal := c.value? (allowOpaque := true) == w.value? (allowOpaque := true)
  IO.println s!"COPY\t{n}\t{owner.toNat}\t{i}\t{kind c}\t{kind w}\t{sig}\t{group}\t{equal}"

def run : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Ruler170.WeightLimit}] {}
  let modules := env.header.moduleNames
  let data := env.header.moduleData
  unless modules.size == data.size do fail "header mismatch"
  let mut owner : Std.HashMap Name Nat := {}
  let mut repeated : NameSet := {}
  let mut count := 0
  let mut copies := 0
  for i in [:data.size] do
    let d := data[i]!
    let m := modules[i]!
    let file ← findOLean m
    unless (← file.pathExists) do fail s!"missing module {m}"
    unless d.constants.size == d.constNames.size do fail s!"size {m}"
    let mut skipped := 0
    let mut axs := 0
    for n in d.constNames, c in d.constants do
      unless c.name == n do fail s!"name {m} {n}"
      if c.isUnsafe || c.isPartial then skipped := skipped + 1
      if c.isAxiom then
        axs := axs + 1
        if m.getRoot == `Ruler170 || m.getRoot == `SparseRulers then
          IO.println s!"AX\t{i}\t{n}"
      if let some prev := owner[n]? then
        unless repeated.contains n do
          let first := data[prev]!
          let some start := first.constants.find? (fun p => p.name == n)
            | fail s!"missing first copy {n}"
          compareCopy n prev start env
          repeated := repeated.insert n
          copies := copies + 1
        compareCopy n i c env
        copies := copies + 1
      else
        owner := owner.insert n i
      count := count + 1
    IO.println s!"MOD\t{i}\t{m}\t{file}\t{d.constants.size}\t{skipped}\t{axs}"
    for dep in d.imports do
      IO.println s!"IMPORT\t{i}\t{dep.module}"
  unless env.constants.map₁.size == owner.size do fail "unmatched environment"
  let names := repeated.toList.length
  IO.println s!"MERGE PASS {modules.size} {count} {owner.size} {names} {copies}"
end MergedAudit

def main : IO Unit := MergedAudit.run
