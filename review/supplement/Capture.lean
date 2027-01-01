import Lean

/-!
Selected statement inventory and type comparison. This audit imports the
same environment as the primary checks. It builds no mathematics. The
expression writer and kernel controls are adapted from UnionAudit.lean.
-/
open Lean
namespace Supplement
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

/-- The kernel accepts an exact copy of a theorem under a new name, and rejects the
copy whose type is `False` and the copy whose proof is `True.intro`. -/
def control (env : Kernel.Environment) (theoremName : Name) : IO Unit := do
  let some (.thmInfo th) := env.find? theoremName | fail s!"lost theorem {theoremName}"
  let n := `Supplement.exactCopy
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


structure Selection where
  name : Name
  kind : String
  owner : Name
  role : String

def readNames (env : Environment) (spec : System.FilePath) : IO (Array Selection) := do
  let mut result := #[]
  let mut seen : NameSet := {}
  for line in (← IO.FS.lines spec) do
    let [label,k,m,r,_] := line.splitOn "\t" | fail "invalid declaration list"
    let n := label.toName
    if seen.contains n then fail s!"duplicate declaration {n}"
    seen := seen.insert n
    let ci ← get env n
    let some idx := env.getModuleIdxFor? n | fail s!"owner of {n}"
    unless env.header.moduleNames[idx]! == m.toName do fail s!"wrong owner of {n}"
    unless kind ci == k && !ci.isUnsafe && !ci.isPartial do fail s!"kind of {n}"
    unless ["primary","core","additional","transitive"].contains r do fail s!"role of {n}"
    result := result.push (⟨n,k,m.toName,r⟩ : Selection)
  return result

/-- Each graph includes constructors, rules, projection and literal primitives. -/
def graph (env : Environment) (roots : Array Name) (out : System.FilePath) : IO NameSet := do
  let nodes ← IO.FS.Handle.mk out .write
  let mut todo := roots.toList
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut count := 0
  let mut entries := 0
  let mods := env.header.moduleNames
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let ci ← get env n
    if ci.isUnsafe || ci.isPartial then fail s!"unsafe dependency {n}"
    if ci.isAxiom then
      unless allowed.contains n do fail s!"unapproved axiom {n}"
      axioms := axioms.insert n
    let some idx := env.getModuleIdxFor? n | fail s!"missing owner of {n}"
    seen := seen.insert n
    let refs ← edges ci
    nodes.putStrLn s!"{n}\t{mods[idx]!}\t{kind ci}"
    count := count + refs.size
    entries := entries + 1
    for (_,m) in refs do todo := m :: todo
  nodes.flush
  for n in allowed do
    unless axioms.contains n do fail s!"missing expected axiom {n}"
  IO.println s!"GRAPH {roots.size} {entries} {count}"
  (← IO.getStdout).flush
  return seen

/-- Exact class, owner, level parameters, binder shape and type. Store a
definition's body as well. Theorem proofs are compared directly against
the export during the structural pass. -/
def capture (env : Environment) (claims : Array Selection) (dir : System.FilePath) : IO Unit := do
  let table ← IO.mkRef ({} : Std.HashMap Expr Nat)
  let out ← IO.FS.Handle.mk (dir / "terms.ndjson") .write
  let decls ← IO.FS.Handle.mk (dir / "claims.ndjson") .write
  for q in claims do
    let ci ← get env q.name
    let t ← record table out ci.type
    let body ← if let .defnInfo d := ci then
      pure (toJson (← record table out d.value))
    else pure Json.null
    decls.putStrLn (Json.arr #[.arr (path q.name),.arr (path q.owner),.str q.kind,
      .arr (ci.levelParams.toArray.map fun u => .arr (path u)),toJson ci.type.isForall,toJson t,body]).compress
  out.flush
  decls.flush
  IO.println s!"STATEMENTS {claims.size} {(← table.get).size}"
  (← IO.getStdout).flush

def run (spec out : System.FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Ruler170.WeightLimit}] {}
  let claims ← readNames env spec
  let main := (claims.filter (·.role == "primary")).map (·.name)
  let extra := (claims.filter (·.role == "additional")).map (·.name)
  let probes := (claims.filter (fun q => q.role == "additional" && q.kind == "thm")).map (·.name)
  capture env claims out
  let first ← graph env main (out / "core.tsv")
  let second ← graph env extra (out / "extra.tsv")
  for q in claims do
    let inFirst := q.role == "primary" || q.role == "core"
    unless first.contains q.name == inFirst do fail s!"primary coverage of {q.name}"
    unless inFirst || second.contains q.name do fail s!"uncovered claim {q.name}"
    IO.println s!"MEMBER {q.name} {first.contains q.name} {second.contains q.name}"
  for n in probes do control env.toKernelEnv n
  IO.println s!"INVENTORY PASS {claims.size} {main.size} {extra.size} {probes.size}"

end Supplement

def main (args : List String) : IO Unit := do
  let [spec,out] := args | throw (IO.userError "list and output directory")
  Supplement.run spec out
