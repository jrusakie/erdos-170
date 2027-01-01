module

public import Ruler170.RapidPrice
public import Ruler170.Corrected

/-! La convención puntual en los intercambios de variable. Sólo al integrar se descartan nudos. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

open Ruler170.Stationary

structure Grid where
  d : ℕ
  hd : 0 < d
  s : ℤ

theorem eval_continuous (p : Row) : Continuous (eval p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    change Continuous (fun x : ℝ ↦ (a:ℝ) + x * eval p x)
    exact continuous_const.add (continuous_id.mul ih)

theorem measurable_lines (u : Sheet) : Measurable (lines u) := by
  induction u with
  | nil => exact measurable_const
  | cons j u ih =>
    rw [show lines (j::u) = ray j + lines u from funext (lines_cons j u)]
    exact ((eval_continuous j.2).measurable.indicator measurableSet_Ici).add ih

namespace Grid
variable (b : Grid)

def front : ℚ := (b.s:ℚ)/b.d
theorem pos : (0:ℝ) < b.d := by exact_mod_cast b.hd

theorem knot : (b.d:ℝ)*b.front = b.s := by
  rw [front,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,mul_div_cancel₀ _ b.pos.ne']

theorem le (x : ℝ) : (b.s:ℝ) ≤ b.d*x ↔ (b.front:ℝ) ≤ x := by
  nth_rw 1 [← b.knot]
  exact mul_le_mul_iff_right₀ b.pos

theorem last (x : ℝ) : (b.d:ℝ) ≤ b.d*x ↔ 1 ≤ x := by
  have h : (b.d:ℝ)*1 ≤ b.d*x ↔ 1 ≤ x := mul_le_mul_iff_right₀ b.pos
  simpa only [mul_one] using h

noncomputable def value (f : Chart) (x : ℝ) := f.val (b.d*x)
noncomputable def inside (f : Chart) : ℝ → ℝ :=
  (Icc (b.front:ℝ) 1).indicator (b.value f)

def whole (f : Chart) := f.band b.s b.d
def reverse (f : Chart) := f.turned b.s b.d
def pair (f g : Chart) := Chart.productAt b.d b.hd f g
def star (f g : Chart) := b.pair (b.whole f) (b.whole g)
def cross (f g : Chart) := b.pair (b.reverse f) (b.whole g)

theorem on_grid (f : Chart) {x : ℝ} (h : x ∈ Icc (b.front:ℝ) 1) :
    b.inside f x = f.val (b.d*x) := indicator_of_mem h _

theorem vector (f : Chart) (z : ℚ) (cond : ∀ x ∈ Icc (b.front:ℝ) 1, |b.value f x| ≤ (z:ℝ))
    (p : 0 ≤ z) : Piece b.front (b.inside f) := by
  refine ⟨?_,⟨z,?_⟩,?_⟩
  · have H : Measurable (b.value f) :=
      ((measurable_lines f.list).comp (measurable_const.mul measurable_id)).div_const _
    exact H.indicator measurableSet_Icc
  · intro x
    by_cases h : x ∈ Icc (b.front:ℝ) 1
    · rw [inside,indicator_of_mem h]
      exact cond x h
    rw [inside,indicator_of_notMem h,abs_zero]
    exact_mod_cast p
  intro t ht
  exact indicator_of_notMem ht _

variable {b : Grid} (hz : b.front ≤ 1)
include hz

theorem whole_eq (f : Chart) {x : ℝ} (h : x ≠ 1) :
    b.value (b.whole f) x = b.inside f x := by
  have H : (b.front:ℝ) ≤ 1 := by exact_mod_cast hz
  simp only [value,whole,Chart.band_ok,Int.cast_natCast,b.le,b.last,inside,indicator,mem_Icc]
  by_cases a : (b.front:ℝ) ≤ x
  · rcases h.lt_or_gt with y|y
    · simp [a,y.le,y.not_ge]
    simp [a,y.le,y.not_ge]
  simp [a,show ¬ 1 ≤ x from fun t ↦ a (H.trans t)]

theorem reverse_eq (f : Chart) :
    ∀ᵐ x ∂volume, b.value (b.reverse f) x = b.inside f (-x) := by
  have h : ∀ᵐ x ∂volume, ∀ i : ℤ, -(b.d*x:ℝ) ≠ i := by
    refine ae_all_iff.mpr fun i ↦ ?_
    filter_upwards [volume.ae_ne (-(i:ℝ)/b.d)] with x k
    exact fun e ↦ k ((eq_div_iff b.pos.ne').mpr (by linarith only [e]))
  filter_upwards [h,volume.ae_ne (-1:ℝ)] with x hx h1
  rw [← whole_eq hz f (show -x ≠ 1 from fun e ↦ h1 (by linarith only [e]))]
  simp only [value,reverse,Chart.turned_ok b.s b.d f hx,whole,mul_neg]

theorem star_val (f g : Chart) (t : ℝ) :
    b.value (b.star f g) t = ∫ x, b.inside f x * b.inside g (t-x) := by
  rw [value,star,pair,Chart.product_val]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (t-1)] with x a z
  exact congrArg₂ (· * ·) (whole_eq hz f a)
    (whole_eq hz g (show t-x ≠ 1 from fun e ↦ z (by linarith only [e])))

theorem cross_val (f g : Chart) (t : ℝ) :
    b.value (b.cross f g) t = corr (b.inside f) (b.inside g) t := by
  rw [value,cross,pair,Chart.product_val,corr,
    ← integral_neg_eq_self (fun x ↦ b.inside f x * b.inside g (x+t)) volume]
  apply integral_congr_ae
  filter_upwards [reverse_eq hz f,volume.ae_ne (t-1)] with x a z
  rw [neg_add_eq_sub]
  exact congrArg₂ (· * ·) a
    (whole_eq hz g (show t-x ≠ 1 from fun e ↦ z (by linarith only [e])))

theorem read_zero (q f : Chart) :
    ((b.pair (b.reverse q) f).sample 0:ℝ) = ∫ x, b.inside q x * b.value f x := by
  rw [Chart.sample_ok,Int.cast_zero,← mul_zero (b.d:ℝ),pair,Chart.product_val,
    ← integral_neg_eq_self (fun x ↦ b.inside q x * b.value f x) volume]
  apply integral_congr_ae
  filter_upwards [reverse_eq hz q] with x a
  rw [zero_sub]
  exact congrArg (· * b.value f (-x)) a

end Grid

end Ruler170.Rapid
#print axioms Ruler170.Rapid.Grid.cross_val
#print axioms Ruler170.Rapid.Grid.read_zero
