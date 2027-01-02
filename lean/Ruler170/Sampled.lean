module

public import Ruler170.Quadrature
public import Ruler170.Mesh
public import Ruler170.Multiplier
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The two sample matrices

Only the sign of the first argument of the kernel changes on transposition.
The matrix inequalities and cell oscillations below refer exclusively
to the trial function, even when the equation uses a nearby function.
-/

@[expose] public section
open Matrix MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Mesh

inductive Side | primal | dual

def diff : Side → ℝ → ℝ → ℝ
  | .primal, t, y => y-t
  | .dual, t, y => t-y

def kernel (k : Side) (f : ℝ → ℝ) (t y : ℝ) := f (diff k t y) + f (t+y)

def op : Side → ℝ → (ℝ → ℝ) → Action
  | .primal, a, g => linear a g
  | .dual, a, g => adj a g

def sample (k : Side) (h : ℝ → ℝ) (i j : Idx) := kernel k h (node i) (node j)

def mat (k : Side) (h : ℝ → ℝ) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j ↦ dx b₀ * sample k h i j

/-- Finite collection of oscillation tests on the trial polynomials. -/
def Oscillation (k : Side) (h : ℝ → ℝ) (d U : ℝ) : Prop :=
  ∃ E : Idx → Idx → ℝ, (∀ i, ∑ j, E i j ≤ U) ∧
    ∀ i j t y, |t-node i| ≤ dx b₀/2+d → |y-node j| ≤ dx b₀/2+d →
      |kernel k h t y - sample k h i j| ≤ E i j

variable {s a d U : ℝ} {h f g : ℝ → ℝ} {k : Side}

theorem int_kernel (k : Side) (hg : Piece s g) (hf : Piece s f) (t : ℝ) :
    Integrable (fun y ↦ f y * kernel k g t y) := by
  obtain ⟨K,_,hK⟩ := hg.bound
  have H := hg.meas
  refine hf.integrable.mul_bdd (c := K+K) ?_ (Filter.Eventually.of_forall fun _ ↦
    (norm_add_le _ _).trans (add_le_add (hK _) (hK _)))
  cases k <;> unfold kernel diff <;> fun_prop

theorem formula (k : Side) (hg : Piece s g) (hf : Piece s f) (t : ℝ) :
    op k a g f t = a*f t + ∫ y, f y * kernel k g t y := by
  cases k with
  | dual => rfl
  | primal =>
    have i : Integrable (fun y ↦ f y * g (y-t)) := by
      simpa only [sub_eq_add_neg] using hf.product hg.integrable (-t)
    have j : Integrable (fun y ↦ f y * g (t+y)) := by
      simpa only [add_comm t] using hf.product hg.integrable t
    change linear a g f t = a*f t + ∫ y, f y * (g (y-t)+g (t+y))
    simp only [linear,corr,mul_add]
    rw [integral_add i j,← integral_add_right_eq_self (fun y ↦ f y * g (y-t)) t]
    simp only [add_sub_cancel_right,mul_comm (f _) (g _),add_comm t,add_assoc]

theorem regular (k : Side) (hg : Piece s g) : Regular s (op k a g) := by
  cases k with
  | primal =>
    refine ⟨fun f hf ↦ ?_,fun f w hf hw t _ ↦ linear_sub hg hf hw t⟩
    exact ((measurable_const.mul hf.meas).add
      (hg.continuous_corr hf.integrable).measurable).add (hf.continuous_corr hg.integrable).measurable
  | dual =>
    refine ⟨fun f hf ↦ ?_,fun f w hf hw t _ ↦ adj_sub hg hf hw t⟩
    let u := fun t ↦ g (-t)
    have iu : Integrable u := hg.integrable.comp_neg
    have e (x) : symm f g x = corr f u (-x) + corr f g x := by
      unfold corr symm
      rw [← integral_add (hf.product iu _) (hf.product hg.integrable _)]
      congr 1
      funext y
      simp only [u,mul_add,neg_add_rev,neg_neg,sub_eq_add_neg,add_comm]
    have hc : Continuous (symm f g) := by
      rw [funext e]
      exact ((hf.continuous_corr iu).comp continuous_neg).add (hf.continuous_corr hg.integrable)
    exact (measurable_const.mul hf.meas).add hc.measurable

theorem sample_bound (hh : ∀ t, |h t| ≤ 1.6) (i j : Idx) :
    |sample k h i j| ≤ 3.2 :=
  (abs_add_le _ _).trans ((add_le_add (hh _) (hh _)).trans_eq (by norm_num))

theorem variation (d : ℝ) (hg : ∀ t, |g t - h t| ≤ d) (t y : ℝ) :
    |kernel k g t y - kernel k h t y| ≤ 2*d := by
  unfold kernel
  rw [add_sub_add_comm,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hg _) (hg _))

end Ruler170.Stationary.Mesh
#print axioms Ruler170.Stationary.Mesh.formula
