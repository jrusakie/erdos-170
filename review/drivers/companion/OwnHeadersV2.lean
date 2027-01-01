import Lean

/- Read-only, from the isolated project.  It never writes an olean. -/
open Lean

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "module file required")
  initSearchPath (← findSysroot)
  for dir in (← searchPathRef.get) do
    IO.println s!"SEARCH\t{dir}"
  let mut count := 0
  let mut resolved : NameSet := {}
  for s in (← IO.FS.lines file) do
    let m := (s.splitOn ".").foldl Name.mkStr Name.anonymous
    let f ← findOLean m
    unless (← f.pathExists) do throw (IO.userError s!"missing module {m}")
    let (md, _) ← readModuleData f
    IO.println s!"MODULE\t{m}\t{f}"
    for i in md.imports do
      let k := i.module
      IO.println s!"IMPORT\t{m}\t{k}"
      unless resolved.contains k do
        let child ← findOLean k
        unless (← child.pathExists) do throw (IO.userError s!"missing import {k}")
        IO.println s!"RESOLVED\t{k}\t{child}"
        resolved := resolved.insert k
    count := count + 1
  IO.println s!"HEADER PASS {count}"
