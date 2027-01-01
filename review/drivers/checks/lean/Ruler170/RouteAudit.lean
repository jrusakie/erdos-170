module

import Lean

/-! Lectura de las cabeceras públicas de la ruta privada. Este módulo auxiliar
no forma parte de las importaciones de la demostración. Se mantienen los
mapeos hasta la salida del proceso para conservar los nombres leídos. -/

open Lean
namespace RouteAudit

private def inspect (root : Name) : IO Unit := do
  let some gold ← IO.getEnv "ROOT" | throw (IO.userError "Falta ROOT")
  let cache := (gold : System.FilePath) / "work" / "ship" / "Erdos170-3.1.0" / "lean"
  let mut known : NameSet := {}
  known := known.insert `FormalConjecturesUtil
  for line in (← IO.FS.lines (cache / "checks" / "recovered.sha256")) do
    let [_, rel] := line.splitOn "  " | throw (IO.userError s!"Entrada ilegible {line}")
    let src := (rel : System.FilePath).withExtension ""
    let m := src.components.drop 1 |>.foldl Name.mkStr Name.anonymous
    known := known.insert m
  let mut seen : NameSet := {}
  let mut todo := [root]
  while let m :: ms := todo do
    todo := ms
    if seen.contains m then continue
    seen := seen.insert m
    let obj ← findOLean m
    let (data, _) ← readModuleData obj
    IO.println s!"PATH {m} {obj}"
    let mut names := #[m.toString]
    for child in data.imports do
      let n := child.module
      if n.getRoot == `Ruler170 || known.contains n then
        names := names.push n.toString
        todo := n :: todo
    IO.println s!"EDGE {String.intercalate " " names.toList}"
  IO.println "END_EDGES"

#eval inspect `Ruler170.FocusQuestion

end RouteAudit
