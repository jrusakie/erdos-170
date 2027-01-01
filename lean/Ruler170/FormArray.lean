module

public import Ruler170.FormPositive

/-!
# Bounded arrays and symmetrization on the mesh

Intermediate arrays need not be symmetric. Only the arithmetic mean
of an array and its transpose enters the quadratic operator.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Array2 where
  val : ℝ → ℝ → ℝ
  meas : Measurable (Function.uncurry val)
  bound : ∃ C : ℝ, ∀ x y, |val x y| ≤ C

namespace Array2
variable (U V : Array2) {f g : ℝ → ℝ}

def kernel (K : Kernel) : Array2 := ⟨K.val,K.meas,K.bound⟩

def transpose : Array2 where
  val x y := U.val y x
  meas := U.meas.comp measurable_swap
  bound := by
    obtain ⟨c,b⟩ := U.bound
    exact ⟨c,fun x y ↦ b _ _⟩

def add : Array2 where
  val x y := U.val x y + V.val x y
  meas := U.meas.add V.meas
  bound := by
    obtain ⟨C,c⟩ := U.bound
    obtain ⟨D,d⟩ := V.bound
    exact ⟨C+D,fun x y ↦ (abs_add_le ..).trans (add_le_add (c x y) (d x y))⟩

def scale (a : ℝ) : Array2 where
  val x y := a * U.val x y
  meas := measurable_const.mul U.meas
  bound := by
    obtain ⟨C,c⟩ := U.bound
    refine ⟨|a| * C,fun x y ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (c x y) (abs_nonneg _)

def sym : Kernel where
  val x y := (U.val x y + U.val y x)/2
  meas := (U.meas.add U.transpose.meas).div_const _
  bound := by
    obtain ⟨C,c⟩ := U.bound
    refine ⟨C,fun x y ↦ ?_⟩
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le (U.val x y) (U.val y x),c x y,c y x]
  even x y := by rw [add_comm]

def pair (f g : ℝ → ℝ) :=
  ∫ z : ℝ × ℝ, f z.1 * g z.2 * U.val z.1 z.2 ∂volume.prod volume

def value (f : ℝ → ℝ) := U.pair f f

theorem integrable (a : Signal f) (b : Signal g) :
    Integrable (fun z : ℝ × ℝ ↦ f z.1 * g z.2 * U.val z.1 z.2)
      (volume.prod volume) := by
  obtain ⟨C,c⟩ := U.bound
  exact (a.first.mul_prod b.first).mul_bdd (c := C) U.meas.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ (Real.norm_eq_abs _).trans_le (c _ _))

theorem reverse (a : Signal f) (b : Signal g) : U.transpose.pair f g = U.pair g f := by
  rw [pair,pair,integral_prod _ (U.transpose.integrable a b),
    integral_prod_symm _ (U.integrable b a)]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_comm (f x)]
  rfl

theorem remove_sym (a : Frame f) : U.sym.operator.form f = U.value f := by
  refine (U.sym.formula a a.signal).trans ?_
  have E : U.transpose.value f = U.value f := U.reverse a.signal a.signal
  change (∫ z : ℝ × ℝ, f z.1 * f z.2 * ((U.val z.1 z.2 + U.transpose.val z.1 z.2)/2)
    ∂volume.prod volume) = _
  simp only [← mul_div_assoc,mul_add,integral_div]
  rw [integral_add (U.integrable a.signal a.signal) (U.transpose.integrable a.signal a.signal)]
  change (U.value f + U.transpose.value f)/2 = _
  rw [E]
  ring

theorem add_value (a : Signal f) : (U.add V).value f = U.value f + V.value f := by
  simp only [value,pair,add,mul_add]
  exact integral_add (U.integrable a a) (V.integrable a a)

theorem scale_value (f : ℝ → ℝ) (a : ℝ) : (U.scale a).value f = a * U.value f := by
  rw [value,pair,value,pair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_left_comm _ a _)

end Array2
end Ruler170.Forms
#print axioms Ruler170.Forms.Array2.remove_sym
