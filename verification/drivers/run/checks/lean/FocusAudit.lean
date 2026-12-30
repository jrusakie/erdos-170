import Lean
import Lean.Replay

/-!
Comprobador de la clausura de los objetivos finales de GOLD. Adaptación local
de full/repo/lean/checks/Audit.lean. Se lee sólo la lista de conclusiones
esperadas. El recorrido parte de los tipos y los términos presentes en los
objetos que se emplean en la exportación. Ningún módulo matemático lo importa.
-/
open Lean
namespace FocusAudit

abbrev Table := Std.HashMap Name ConstantInfo
abbrev Edges := Array (String × Name)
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


def targets (env : Environment) (spec : System.FilePath) : IO (Array Name × Array Name) := do
  let mut roots := #[]
  let mut probes := #[]
  for line in (← IO.FS.lines spec) do
    let [k,word] := line.splitOn "\t" | fail s!"fila sin clase {line}"
    let n := word.toName
    if roots.contains n then fail s!"nombre repetido {n}"
    let d ← get env n
    match k with
    | "closed" =>
      unless kind d == "thm" && !d.type.isForall && d.levelParams.isEmpty do
        fail s!"parámetros no previstos en {n}"
      probes := probes.push n
    | "theorem" =>
      unless kind d == "thm" do fail s!"no es teorema {n}"
      probes := probes.push n
    | "def" =>
      unless kind d == "def" do fail s!"no es definición {n}"
    | _ => fail s!"clase inesperada {k}"
    IO.println s!"ROOT {k} {n}"
    roots := roots.push n
  for n in #[`Ruler170.Question.erdos170,`Erdos170.erdos170.determination,
      `Erdos170.erdos170.restricted_lower,`Erdos170.erdos170.lower_by_rigidity,
      `Ruler170.Rapid.Construct.check_complete,`Erdos170.erdos170.effective_limit] do
    unless probes.contains n do fail s!"falta conclusión obligatoria {n}"
  return (roots,probes)

/-- Transitive closure of the selected roots. Rejects unsafe constants and other axioms. -/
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

/- The comparison below keeps bound indices, levels, literals and every
expression constructor used by the kernel. Binder names, binder presentation
and expression metadata are intentionally ignored. -/
private def path : Name → Array Json
  | .anonymous => #[]
  | .str p s => (path p).push (toJson s)
  | .num p k => (path p).push (toJson k)

private partial def universeTree : Level → Json
  | .zero => toJson (0 : Nat)
  | .succ u => .arr #[.str "succ", universeTree u]
  | .max u v => .arr #[.str "max", universeTree u, universeTree v]
  | .imax u v => .arr #[.str "imax", universeTree u, universeTree v]
  | .param n => .arr #[.str "param", .arr (path n)]
  | .mvar _ => .str "unexpected metavariable"

private partial def record (table : IO.Ref (Std.HashMap Expr Nat))
    (out : IO.FS.Handle) (e : Expr) : IO Nat := do
  if let .mdata _ t := e then return ← record table out t
  if let some i := (← table.get)[e]? then return i
  let row : Array Json ← match e with
    | .bvar i => pure #[.str "bvar",toJson i]
    | .sort u => pure #[.str "sort",universeTree u]
    | .const n us => pure #[.str "const",.arr (path n),.arr (us.toArray.map universeTree)]
    | .lit (.natVal n) => pure #[.str "natVal",.str (toString n)]
    | .lit (.strVal s) => pure #[.str "strVal",.str s]
    | .proj n i t => do
      pure #[.str "proj",.arr (path n),toJson i,toJson (← record table out t)]
    | .app f a => do
      pure #[.str "app",toJson (← record table out f),toJson (← record table out a)]
    | .lam _ t b _ => do
      pure #[.str "lam",toJson (← record table out t),toJson (← record table out b)]
    | .forallE _ t b _ => do
      pure #[.str "forallE",toJson (← record table out t),toJson (← record table out b)]
    | .letE _ t v b _ => do
      pure #[.str "letE",toJson (← record table out t),toJson (← record table out v),
        toJson (← record table out b)]
    | _ => fail "free variable or metavariable"
  let i := (← table.get).size
  table.modify (·.insert e i)
  out.putStrLn (Json.arr row).compress
  return i

def signatures (env : Environment) (roots : Array Name) (dir : System.FilePath) : IO Unit := do
  let table ← IO.mkRef ({} : Std.HashMap Expr Nat)
  let out ← IO.FS.Handle.mk (dir / "terms.ndjson") .write
  let decls ← IO.FS.Handle.mk (dir / "roots.ndjson") .write
  for n in roots do
    let c ← get env n
    let some v := c.value? (allowOpaque := true) | fail s!"no value {n}"
    let t ← record table out c.type
    let b ← record table out v
    decls.putStrLn (Json.arr #[.arr (path n),.arr (c.levelParams.toArray.map fun u => .arr (path u)),
      toJson t,toJson b]).compress
  out.flush
  decls.flush
  IO.println s!"TERMS {roots.size} {(← table.get).size}"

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
  let n := `FocusAudit.probe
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


def run (mode : String) (spec out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  if mode == "sample" then
    let env ← importModules #[{module := `Ruler170.FocusSection13}] {}
    let roots := #[`Ruler170.Focus.Lite.Path.Section13.paidS13]
    let cs ← closure env roots (some out)
    signatures env roots out
    IO.println s!"SAMPLE PASS {roots.size} {cs.size}"
    return
  let env ← importModules #[{module := `Ruler170.FocusQuestion}] {}
  let (roots,probes) ← targets env spec
  if mode == "graph" then
    let cs ← closure env roots (some out)
    signatures env roots out
    for n in probes do control env.toKernelEnv n
    IO.println s!"GRAPH PASS {roots.size} {probes.size} {cs.size}"
  else if mode == "replay" then
    let cs ← closure env roots none
    (← IO.getStdout).flush
    let k ← fresh cs
    for n in roots do
      let some d := k.find? n | fail s!"falta {n}"
      IO.println s!"REPLAYED {kind d} {n}"
    for n in probes do control k n
    IO.println s!"REPLAY PASS {roots.size} {probes.size} {cs.size}"
  else fail s!"modo desconocido {mode}"

end FocusAudit

def main (args : List String) : IO Unit := do
  let [mode,spec,out] := args | throw (IO.userError "modo, lista, directorio")
  FocusAudit.run mode spec out
