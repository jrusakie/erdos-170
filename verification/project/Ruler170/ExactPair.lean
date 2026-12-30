module

public import Ruler170.ExactCurve
public import Ruler170.Correlation

/-!
# Two exact identities for a finite sum of jumps

The high trace is used for the right factor and the low trace for the
left one. Each product is integrable even when the individual traces
are unbounded. The other identity computes a cell mean.
-/

@[expose] public section
open MeasureTheory Set Finset

namespace Ruler170.Exact.Curve
open Stationary

def against (j : Gate) (g : Curve) : Curve := g.map (j.pair)

def cross (f g : Curve) : Curve := pack (f.flatMap fun j ↦ against j g)

def collect : {n : ℕ} → (Fin n → Curve) → Curve
  | 0, _ => []
  | n+1, f => f 0 ++ collect (fun i : Fin n ↦ f i.succ)

def many (n : ℕ) (f : ℕ → Curve) : Curve := collect fun i : Fin n ↦ f i.val

variable (f g : Curve) (j : Gate) (t : ℝ)

theorem val_collect {n : ℕ} (u : Fin n → Curve) :
    val (collect u) t = ∑ i, val (u i) t := by
  induction n with
  | zero => simp [collect,val_nil]
  | succ n ih => rw [collect,val_add,ih,Fin.sum_univ_succ]

theorem val_many (n : ℕ) (u : ℕ → Curve) :
    val (many n u) t = ∑ i ∈ range n, val (u i) t := by
  rw [many,val_collect,← Fin.sum_univ_eq_sum_range]

theorem int_gate :
    Integrable (fun x ↦ j.low x * val g (x+t)) ∧
    (∫ x, j.low x * val g (x+t)) = val (against j g) t := by
  induction g with
  | nil => simp [against,val]
  | cons k g ih =>
    have e : (fun x ↦ j.low x * val (k::g) (x+t)) =
        fun x ↦ j.low x * k.val (x+t) + j.low x * val g (x+t) := by
      funext x
      rw [val_cons,mul_add]
    rw [e]
    refine ⟨(j.integrable k t).add ih.1,?_⟩
    change _ = val (j.pair k :: against j g) t
    rw [integral_add (j.integrable k t) ih.1,ih.2,j.integral,val_cons]

theorem int_curve :
    Integrable (fun x ↦ (val f x - free f x) * val g (x+t)) ∧
    (∫ x, (val f x - free f x) * val g (x+t)) =
      val (f.flatMap fun j ↦ against j g) t := by
  induction f with
  | nil => simp [val,free]
  | cons i f ih =>
    have e : (fun x ↦ (val (i::f) x - free (i::f) x) * val g (x+t)) =
        fun x ↦ i.low x * val g (x+t) + (val f x-free f x) * val g (x+t) := by
      funext x
      rw [val_cons,free_cons,Gate.low]
      ring
    obtain ⟨h,E⟩ := int_gate g i t
    rw [e]
    refine ⟨h.add ih.1,?_⟩
    rw [integral_add h ih.1,E,ih.2,List.flatMap_cons,val_add]

theorem val_cross (hf : Balanced f) : val (cross f g) t = corr (val f) (val g) t := by
  rw [cross,val_pack,← (int_curve f g t).2,corr]
  simp only [hf _,sub_zero]

theorem locally (a b : ℝ) : IntervalIntegrable (val f) volume a b := by
  induction f with
  | nil => exact intervalIntegrable_const
  | cons i f ih =>
    rw [show val (i::f) = i.val + val f from funext (val_cons f i)]
    exact (i.locally a b).add ih

theorem total_val (a b : ℚ) (h : a ≤ b) :
    (total f a b:ℝ) = ∫ x in (a:ℝ)..(b:ℝ), val f x := by
  induction f with
  | nil => simp [total,val]
  | cons i f ih =>
    have e : total (i::f) a b = i.area a b + total f a b := by simp [total]
    rw [e, Rat.cast_add,ih,← i.area_cast _ _ h,
      show val (i::f) = fun t ↦ i.val t + val f t from funext (val_cons f i)]
    exact (intervalIntegral.integral_add (i.locally _ _) (locally f _ _)).symm

theorem balanced_strip (a b : ℚ) : Balanced (strip a b f) := balanced_band _ _ _

theorem Balanced.pack {f : Curve} (h : Balanced f) : Balanced (Curve.pack f) :=
  fun x ↦ (free_pack f x).trans (h x)

theorem Balanced.add {f g : Curve} (hf : Balanced f) (hg : Balanced g) :
    Balanced (f++g) := by
  intro x
  rw [free_add,hf x,hg x,zero_add]

theorem Balanced.scale {f : Curve} (hf : Balanced f) (a : ℚ) :
    Balanced (Curve.scale a f) := by
  intro x
  rw [free_scale,hf x,mul_zero]

end Ruler170.Exact.Curve
#print axioms Ruler170.Exact.Curve.val_cross
#print axioms Ruler170.Exact.Curve.total_val
