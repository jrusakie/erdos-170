module

public import Ruler170.FocusRaise

/-! Una comprobación aritmética de una fila prueba la misma desigualdad
en el modelo real. No se utiliza la evaluación nativa. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus.Lite

def Claim.raise : Claim → Focus.Claim
  | beam k v => .beam k v.raise
  | shade k c => .shade k c
  | win w => .win w.raise
  | stairs i j a b => .stairs i j a b
  | spread p => .spread p
  | zero => .zero

theorem Claim.left_eq (o : Claim) : o.left = o.raise.left := by
  cases o with
  | beam k v => rw [left,atCol_eq]; rfl
  | _ => rfl

theorem Claim.right_eq (o : Claim) : o.right = o.raise.right := by
  cases o with
  | shade k c => rw [right,atCol_eq]; rfl
  | _ => rfl

theorem Claim.gates_eq (o : Claim) : o.gates.raise = o.raise.gates := by
  cases o with
  | win w => exact w.code_eq R
  | _ => rfl

theorem Claim.valid_eq (o : Claim) : o.valid = o.raise.valid := by
  cases o with
  | win w => exact w.valid_eq
  | _ => rfl

theorem patch_eq (f : ℕ → ℤ) (n : ℕ) : patchWord f n = Focus.patchWord f n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [patchWord,Focus.patchWord,ih]

theorem moment_eq (p : ℤ) : moment p = Focus.moment p := by
  simp only [moment,Focus.moment,patch_eq]
  rfl

theorem Claim.main_eq (o : Claim) (a : Tile) (n : ℕ) (w : Steps) (l : ℤ) :
    o.mainCheck a n w l = o.raise.mainCheck a n w l := by
  cases o with
  | spread p =>
    rw [mainCheck,raise,Focus.Claim.mainCheck,assessMoment,moment_eq]
    rfl
  | _ => rfl

def Row.raise (r : Row) : Focus.Row :=
  ⟨r.modes.map Mode.raise,r.items.map Item.raise,r.l,r.r,r.first,r.other⟩

theorem Row.test_eq (r : Row) (A : Atlas) (s : Ledger) (o : Claim) :
    r.test A s o = r.raise.test (upA A) (upL s) o.raise := by
  have H := Mode.collection Mode.left_eq r.modes
  have K := Mode.collection Mode.right_eq r.modes
  have W := Item.collection r.items
  simp only [raise,test,Focus.Row.test,H,K,Claim.left_eq,Claim.right_eq,
    Claim.main_eq,Claim.valid_eq,List.all_map,Function.comp_def]
  have F : Mode.ok A = fun m ↦ m.raise.ok (upA A) := funext (Mode.ok_eq A)
  have G : Item.check s = fun m ↦ m.raise.check (upL s) := funext (Item.ok_eq s)
  rw [F,G,← W,← o.gates_eq]
  rfl

theorem Row.bid_eq (r : Row) (A : Atlas) (s : Ledger) :
    r.bid A s = r.raise.bid (upA A) (upL s) := by
  simp only [raise,bid,Focus.Row.bid,Mode.credit,Focus.Mode.credit,Item.credit,
    Focus.Item.credit,List.map_map,Function.comp_def]
  have F : Mode.price A = fun m ↦ m.raise.price (upA A) := funext (Mode.price_eq A)
  have G : Item.price s = fun m ↦ m.raise.price (upL s) := funext (Item.price_eq s)
  rw [F,G]
  rfl

theorem Row.sound {μ : Measure ℝ} [IsFiniteMeasure μ] {r : Row} {A : Atlas}
    {s : Ledger} {o : Claim} (h : Sized μ) (k : Valid μ (upA A)) (g : Holds μ (upL s))
    (p : r.test A s o = true) : (r.bid A s:ℝ) ≤ o.raise.value μ := by
  rw [test_eq] at p
  rw [bid_eq]
  exact Focus.Row.sound h k g p

end Ruler170.Focus.Lite
open Ruler170.Focus.Lite
#print axioms Row.test_eq
#print axioms Row.bid_eq
#print axioms Row.sound
