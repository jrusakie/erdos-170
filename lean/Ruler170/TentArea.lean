module

public import Ruler170.TentOverlap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Area of a truncated triangular test

At the last required lag the rightmost unit of the triangle may be
unavailable. The omitted triangle has area 1/2. Capping the top has
already cost one further unit of area.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section

namespace Ruler170.Balanced

def test (s t d : ℕ) (x : ℝ) := tent t (s*x-d)

theorem test_cont (s t d : ℕ) : Continuous (test s t d) := by
  unfold test tent
  fun_prop

theorem test_nonneg (s t d : ℕ) (x : ℝ) : 0 ≤ test s t d x := le_max_left ..

theorem test_int (s t d : ℕ) {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable (test s t d) μ := by
  apply (integrable_const (μ := μ) (t:ℝ)).mono' (test_cont s t d).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (test_nonneg ..)]
  exact max_le (by positivity) (sub_le_self _ (le_trans (by norm_num) (le_max_left (1:ℝ) _)))

private theorem affine {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (A B : ℝ)
    (h : ∀ x ∈ Icc a b, f x = A*x+B) :
    (∫ x in a..b, f x) = A*((b^2-a^2)/2)+(b-a)*B := by
  have E : EqOn f (fun x => A*x+B) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun x hx => h x hx
  rw [intervalIntegral.integral_congr E,
      intervalIntegral.integral_add
        ((show Continuous (fun x : ℝ => A*x) by fun_prop).intervalIntegrable a b)
        ((show Continuous (fun _ : ℝ => B) by fun_prop).intervalIntegrable a b),
      intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const,smul_eq_mul]

theorem area {s t d : ℕ} (ht : 2 ≤ t) (hst : t ≤ s) (hd : d+t ≤ s+1) :
    ((t:ℝ)^2-3/2)/s ≤ ∫ x in Icc (-1:ℝ) 1, test s t d x := by
  let a := ((d:ℝ)-t)/s
  let b := ((d:ℝ)-1)/s
  let c := ((d:ℝ)+1)/s
  let e := ((d:ℝ)+t-1)/s
  have S : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have T : (2:ℝ) ≤ t := by exact_mod_cast ht
  have A : -1 ≤ a := by
    apply (le_div_iff₀ S).mpr
    linarith only [show (t:ℝ) ≤ s by exact_mod_cast hst, Nat.cast_nonneg (α := ℝ) d]
  have E : e ≤ 1 := by
    apply (div_le_iff₀ S).mpr
    linarith only [show (d:ℝ)+t ≤ s+1 by exact_mod_cast hd]
  have ab : a ≤ b := div_le_div_of_nonneg_right (by linarith only [T]) S.le
  have bc : b ≤ c := div_le_div_of_nonneg_right (by linarith) S.le
  have ce : c ≤ e := div_le_div_of_nonneg_right (by linarith only [T]) S.le
  have ae := ab.trans (bc.trans ce)
  have L : (∫ x in a..b, test s t d x) = s*((b^2-a^2)/2)+(b-a)*(t-(d:ℝ)) := by
    apply affine ab
    rintro x ⟨l,u⟩
    have H := (div_le_iff₀ S).mp l
    have K := (le_div_iff₀ S).mp u
    unfold test tent
    rw [abs_of_nonpos (by linarith only [K]),max_eq_right (show 1 ≤ -(s*x-d) by linarith only [K]),
      max_eq_right (by linarith only [H])]
    ring
  have M : (∫ x in b..c, test s t d x) = 0*((c^2-b^2)/2)+(c-b)*((t:ℝ)-1) := by
    apply affine bc
    rintro x ⟨l,u⟩
    have H := (div_le_iff₀ S).mp l
    have K := (le_div_iff₀ S).mp u
    unfold test tent
    rw [max_eq_left (abs_le.mpr ⟨by linarith only [H],by linarith only [K]⟩),
      max_eq_right (by linarith only [T]),zero_mul,zero_add]
  have R : (∫ x in c..e, test s t d x) =
      -(s:ℝ)*((e^2-c^2)/2)+(e-c)*((t:ℝ)+d) := by
    apply affine ce
    rintro x ⟨l,u⟩
    have H := (div_le_iff₀ S).mp l
    have K := (le_div_iff₀ S).mp u
    unfold test tent
    rw [abs_of_nonneg (by linarith only [H]),max_eq_right (show 1 ≤ s*x-d by linarith only [H]),
      max_eq_right (by linarith only [K])]
    ring
  have I := test_cont s t d
  have eq : ((t:ℝ)^2-3/2)/s = ∫ x in Icc a e, test s t d x := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ae,
      ← intervalIntegral.integral_add_adjacent_intervals
        (I.intervalIntegrable a b) (I.intervalIntegrable b e),
      ← intervalIntegral.integral_add_adjacent_intervals
        (I.intervalIntegrable b c) (I.intervalIntegrable c e),L,M,R]
    unfold a b c e
    field_simp
    ring
  rw [eq]
  exact setIntegral_mono_set I.integrableOn_Icc
    (Filter.Eventually.of_forall (test_nonneg s t d))
    (Filter.Eventually.of_forall (fun _ hx => Icc_subset_Icc A E hx))

end Ruler170.Balanced
#print axioms Ruler170.Balanced.area
