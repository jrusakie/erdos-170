import Lean

/-!
This adaptation of FocusCross.lean compares types and bodies with an index of
the Nanoda input. This is separate from replay. The expression walk shares
work per declaration and does not build a second environment of all terms.
-/
open Lean
namespace SupplementCross

def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

def word (v : ByteArray) (i : Nat) : Nat :=
  let p := 4*i
  v[p]!.toNat + 256 * (v[p+1]!.toNat + 256 * (v[p+2]!.toNat + 256 * v[p+3]!.toNat))

def text (v : ByteArray) (a n : Nat) : IO String := do
  unless a+n ≤ v.size do fail "string index out of range"
  let some s := String.fromUTF8? (v.extract a (a+n)) | fail "invalid UTF-8"
  return s

def readNames (v s : ByteArray) : IO (Array Name) := do
  unless v.size % 16 == 0 && v.size ≥ 16 do fail "name array"
  let mut ns := #[Name.anonymous]
  for i in [1:v.size/16] do
    let j := 4*i
    let p := word v (j+1)
    unless p < i do fail "missing name prefix"
    let x := word v (j+2)
    match word v j with
    | 1 => ns := ns.push (.str ns[p]! (← text s x (word v (j+3))))
    | 2 => ns := ns.push (.num ns[p]! x)
    | _ => fail "unknown name component"
  return ns

structure Tape where
  names : Array Name
  lv : ByteArray
  ex : ByteArray
  aux : ByteArray
  strings : ByteArray
  decls : ByteArray

def load (d : System.FilePath) : IO Tape := do
  let s ← IO.FS.readBinFile (d / "strings.bin")
  let names ← readNames (← IO.FS.readBinFile (d / "names.bin")) s
  let t : Tape := ⟨names, ← IO.FS.readBinFile (d / "levels.bin"),
    ← IO.FS.readBinFile (d / "expressions.bin"), ← IO.FS.readBinFile (d / "extra.bin"),
    s, ← IO.FS.readBinFile (d / "decls.bin")⟩
  unless t.ex.size % 16 == 0 && t.lv.size % 16 == 0 && t.aux.size % 4 == 0 &&
      t.decls.size % 32 == 0 && t.decls.size > 0 do fail "alignment"
  return t

def Tape.levelEq (t : Tape) (i : Nat) (u : Level) : Bool :=
  let tag := word t.lv (4*i)
  let a := word t.lv (4*i+1)
  let b := word t.lv (4*i+2)
  match u with
  | .zero => i == 0
  | .succ p => tag == 1 && t.levelEq a p
  | .max p q => tag == 2 && t.levelEq a p && t.levelEq b q
  | .imax p q => tag == 3 && t.levelEq a p && t.levelEq b q
  | .param n => tag == 4 && t.names[a]! == n
  | .mvar _ => false

def Tape.levelsEq (t : Tape) (a n : Nat) (us : List Level) : Bool := Id.run do
  if us.length != n then return false
  let mut j := a
  for u in us do
    if !t.levelEq (word t.aux j) u then return false
    j := j+1
  return true

def Tape.namesEq (t : Tape) (a n : Nat) (ns : List Name) : Bool := Id.run do
  if ns.length != n then return false
  let mut j := a
  for u in ns do
    if t.names[word t.aux j]! != u then return false
    j := j+1
  return true

/-- Only bound variable indices affect equality, and expression metadata is erased. -/
def Tape.expression (t : Tape) (owner : Name) (k : Nat) (root : Expr) : IO Nat := do
  let mut stack := [(k,root)]
  let mut seen : Std.HashSet (Nat × Expr) := {}
  while let (i,e) :: rest := stack do
    stack := rest
    if seen.contains (i,e) then continue
    seen := seen.insert (i,e)
    let off := 4*i
    unless 4*off < t.ex.size do fail s!"expression index {i} for {owner}"
    let tag := word t.ex off
    let a := word t.ex (off+1)
    let b := word t.ex (off+2)
    let c := word t.ex (off+3)
    if tag == 11 then
      stack := (a,e)::stack
      continue
    match e with
    | .mdata _ sub => stack := (i,sub)::stack
    | .bvar j =>
      unless tag == 1 && a == j do fail s!"variable differs {owner} {i}"
    | .sort u =>
      unless tag == 2 && t.levelEq a u do fail s!"sort differs {owner} {i}"
    | .const n us =>
      unless tag == 3 && t.names[a]! == n && t.levelsEq b c us do
        fail s!"constant differs {owner} {i} {n}"
    | .lit (.natVal n) =>
      unless tag == 4 do fail s!"expected natural {owner} {i}"
      let s ← text t.strings a b
      unless s.toNat? == some n do fail s!"natural differs {owner} {i}"
    | .lit (.strVal s) =>
      unless tag == 5 do fail s!"expected string {owner} {i}"
      unless (← text t.strings a b) == s do fail s!"string differs {owner} {i}"
    | .proj n j sub =>
      unless tag == 6 && t.names[a]! == n && b == j do fail s!"projection differs {owner} {i}"
      stack := (c,sub)::stack
    | .app f x =>
      unless tag == 7 do fail s!"application differs {owner} {i}"
      stack := (a,f)::(b,x)::stack
    | .lam _ d body _ =>
      unless tag == 8 do fail s!"lambda differs {owner} {i}"
      stack := (a,d)::(b,body)::stack
    | .forallE _ d body _ =>
      unless tag == 9 do fail s!"forall differs {owner} {i}"
      stack := (a,d)::(b,body)::stack
    | .letE _ d v body _ =>
      unless tag == 10 do fail s!"let differs {owner} {i}"
      stack := (a,d)::(b,v)::(c,body)::stack
    | _ => fail s!"open expression {owner} {i}"
  return seen.size

def Tape.members (t : Tape) (a : Nat) (ns : List Name) : IO Nat := do
  let n := word t.aux a
  unless t.namesEq (a+1) n ns do fail s!"mutual group or constructor list {a}"
  return a+1+n

def Tape.check (t : Tape) (env : Environment) (num : Nat) : IO (Name × Nat) := do
  let j := num*8
  let w (a : Nat) := word t.decls (j+a)
  let n := t.names[w 0]!
  let some d := env.find? n | fail s!"unknown declaration {n}"
  unless !d.isUnsafe && !d.isPartial && t.namesEq (w 4) (w 5) d.levelParams do
    fail s!"safety or level parameters {n}"
  let mut count ← t.expression n (w 2) d.type
  let mut p := w 6
  let r (a : Nat) := word t.aux a
  let kind := w 1
  if kind ≤ 3 then
    let some v := d.value? (allowOpaque := true) | fail s!"missing expression {n}"
    count := count + (← t.expression n (w 3) v)
  match d with
  | .defnInfo x =>
    unless kind == 1 do fail s!"expected definition {n}"
    p ← t.members p x.all
    let ok := match x.hints with
      | .abbrev => r p == 1
      | .opaque => r p == 2
      | .regular h => r p == 3 && r (p+1) == h.toNat
    unless ok do fail s!"reducibility hints {n}"
    p := p+2
  | .thmInfo x =>
    unless kind == 2 do fail s!"expected theorem {n}"
    p ← t.members p x.all
  | .opaqueInfo x =>
    unless kind == 3 do fail s!"expected opaque {n}"
    p ← t.members p x.all
  | .axiomInfo _ =>
    unless kind == 4 && [`propext,`Classical.choice,`Quot.sound].contains n do
      fail s!"unapproved axiom {n}"
  | .quotInfo _ =>
    unless kind == 5 && #[`Quot,`Quot.mk,`Quot.lift,`Quot.ind][r p]! == n do
      fail s!"quotient primitive {n}"
    p := p+1
  | .inductInfo x =>
    unless kind == 6 do fail s!"expected inductive {n}"
    p ← t.members p x.all
    unless r p == x.numParams && r (p+1) == x.numIndices && r (p+2) == x.numNested &&
        r (p+3) == x.isRec.toNat && r (p+4) == x.isReflexive.toNat do
      fail s!"inductive parameters {n}"
    p ← t.members (p+5) x.ctors
  | .ctorInfo x =>
    unless kind == 7 && t.names[r p]! == x.induct && r (p+1) == x.cidx &&
        r (p+2) == x.numParams && r (p+3) == x.numFields do fail s!"constructor {n}"
    p := p+4
  | .recInfo x =>
    unless kind == 8 do fail s!"expected recursor {n}"
    p ← t.members p x.all
    unless r p == x.numParams && r (p+1) == x.numIndices && r (p+2) == x.numMotives &&
        r (p+3) == x.numMinors && r (p+4) == x.k.toNat && r (p+5) == x.rules.length do
      fail s!"recursor parameters {n}"
    p := p+6
    for q in x.rules do
      unless t.names[r p]! == q.ctor && r (p+1) == q.nfields do fail s!"recursor rule {n}"
      count := count + (← t.expression n (r (p+2)) q.rhs)
      p := p+3
  unless p == w 6+w 7 do fail s!"record length {n}"
  return (n,count)


def compareAll (m : Name) (d : System.FilePath) (literal : Nat) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := m}] {}
  let t ← load d
  let mutated := { t with strings := ← IO.FS.readBinFile (d / "mutated.bin") }
  let mut seen : NameSet := {}
  let mut count := 0
  let mut tested := false
  let total := t.decls.size / 32
  for j in [:total] do
    let (n,c) ← t.check env j
    if seen.contains n then fail s!"duplicate {n}"
    seen := seen.insert n
    count := count+c
    unless tested do
      try
        let _ ← mutated.check env j
      catch e =>
        unless e.toString == s!"natural differs {n} {literal}" do throw e
        IO.println s!"ALTERED NUMERAL REJECTED {n} {literal}"
        tested := true
    if (j+1)%5000 == 0 then
      IO.println s!"CROSS {j+1} {count}"
      (← IO.getStdout).flush
  unless tested do fail "no rejection of the changed natural number"
  IO.println s!"CROSS PASS {total} {t.ex.size/16} {count}"

end SupplementCross

def main (args : List String) : IO Unit := do
  let [moduleName,dir,literal] := args | throw (IO.userError "module, directory, literal")
  let some i := literal.toNat? | throw (IO.userError "literal index")
  SupplementCross.compareAll moduleName.toName dir i
