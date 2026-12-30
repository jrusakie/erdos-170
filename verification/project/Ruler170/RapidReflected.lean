module

public import Ruler170.ExactPair
public import Ruler170.Pairing
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reflection of rational jumps

Complementing the gate's endpoint flag preserves the value even at a cut.
The correction polynomial disappears when the input is balanced.
-/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Rapid.Construct
open Exact PolynomialTrial Stationary

def minusArg : Poly → Poly
  | .nil => .nil
  | .cons a p => .cons a (-(minusArg p))

theorem minusArg_val (p : Poly) (x : ℝ) :
    (minusArg p).val x = p.val (-x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change (a:ℝ) + x * Poly.val (-(minusArg p)) x = (a:ℝ) + -x * Poly.val p (-x)
    rw [Poly.neg,ih,mul_neg,neg_mul]

def otherCut (c : Cut) : Cut := ⟨-c.x,!c.closed⟩

theorem otherCut_on (c : Cut) (x : ℝ) : (otherCut c).onR x ↔ ¬ c.onR (-x) := by
  rcases c with ⟨a,u⟩
  cases u <;> simp [Cut.onR,otherCut] <;> constructor <;> intro H <;> linarith only [H]

def otherGate (j : Gate) : Gate := ⟨otherCut j.cut,-minusArg j.p⟩

theorem otherGate_val (j : Gate) (x : ℝ) :
    (otherGate j).val x = j.val (-x) - j.p.val (-x) := by
  simp only [Gate.val,otherGate,otherCut_on,Poly.neg,minusArg_val]
  by_cases e : j.cut.onR (-x) <;> simp [e]

def flipCurve (f : Curve) : Curve := f.map otherGate

theorem flip_free (f : Curve) (x : ℝ) :
    (flipCurve f).free x = -f.free (-x) := by
  induction f with
  | nil => exact (neg_zero : -(0:ℝ) = 0).symm
  | cons j f ih =>
    change Curve.free (otherGate j :: flipCurve f) x = _
    rw [Curve.free_cons,Curve.free_cons,ih,otherGate,Poly.neg,minusArg_val]
    ring

theorem flip_balanced {f : Curve} (hf : f.Balanced) : (flipCurve f).Balanced := by
  intro t
  rw [flip_free,hf,neg_zero]

theorem flip_val (f : Curve) (x : ℝ) :
    (flipCurve f).val x = f.val (-x) - f.free (-x) := by
  induction f with
  | nil => exact (sub_zero (0:ℝ)).symm
  | cons j f ih =>
    change Curve.val (otherGate j :: flipCurve f) x = _
    rw [Curve.val_cons,Curve.val_cons,Curve.free_cons,ih,otherGate_val]
    ring

def symmetric (q g : Curve) : Curve := (flipCurve q).cross g ++ q.cross g

theorem symmetric_val {s : ℝ} {q g : Curve} (b : q.Balanced)
    (pq : Piece s q.val) (pg : Piece s g.val) (x : ℝ) :
    (symmetric q g).val x = Stationary.symm q.val g.val x := by
  let k := fun t ↦ g.val (-t)
  have ik : Integrable k := pg.integrable.comp_neg
  have E : corr (flipCurve q).val g.val x = corr q.val k (-x) := by
    unfold corr
    rw [← integral_neg_eq_self (fun t ↦ (flipCurve q).val t * g.val (t+x)) volume]
    congr 1
    funext y
    simp only [flip_val,b y,sub_zero,k,neg_add_rev,neg_neg,add_comm]
  rw [symmetric,Curve.val_add,Curve.val_cross _ _ _ (flip_balanced b),
    Curve.val_cross _ _ _ b,E]
  unfold corr Stationary.symm
  rw [← integral_add (pq.product ik _) (pq.product pg.integrable _)]
  congr 1
  funext y
  simp only [k,mul_add,neg_add_rev,neg_neg,sub_eq_add_neg,add_comm]

end Ruler170.Rapid.Construct
#print axioms Ruler170.Rapid.Construct.flip_val
#print axioms Ruler170.Rapid.Construct.symmetric_val
