import Lean

/- Scope audit only. No kernel replay and no changes to any search path.
   The short enumeration in the last section follows LeanChecker.lean
   in leanprover/lean4 v4.36.0 (Apache 2.0) at 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. -/
open Lean

def main (args : List String) : IO Unit := do
  let [file, arg] := args | throw (IO.userError "module inventory and argument required")
  initSearchPath (← findSysroot)
  let sp ← searchPathRef.get
  for p in sp do IO.println s!"SEARCH\t{p}"
  let mut checked := 0
  let mut names : NameSet := {}
  for row in (← IO.FS.lines file) do
    let [s, path] := row.splitOn "\t" | throw (IO.userError "inventory syntax")
    let m := (s.splitOn ".").foldl Name.mkStr Name.anonymous
    if names.contains m then throw (IO.userError s!"duplicate {s}")
    let f ← findOLean m
    unless f.toString == path && (← f.pathExists) do
      throw (IO.userError s!"resolution mismatch {m} {path} {f}")
    names := names.insert m
    checked := checked+1
  IO.println s!"RESOLVED\t{checked}"
  for s in ["FormalConjecturesForMathlib.Geometry.«2d»","FormalConjecturesForMathlib.Geometry.«3d»"] do
    unless names.contains s.toName do throw (IO.userError s!"quoting {s}")
  let target := arg.toName
  unless names.contains target do throw (IO.userError s!"unknown {arg}")
  let mut targets : List Name := []
  for path in (← SearchPath.findAllWithExt sp "olean") do
    if let some m := (← searchModuleNameOfFileName path sp) then
      if target.isPrefixOf m then targets := targets.insert m
  for m in targets do IO.println s!"SELECT\t{m}"
  unless targets == [target] do throw (IO.userError s!"not a single target for {target}")
  IO.println s!"SINGLE\t{target}"
