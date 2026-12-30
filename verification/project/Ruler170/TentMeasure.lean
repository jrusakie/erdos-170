module

public import Ruler170.TentArea
public import Ruler170.Endpoint
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrated correlation and interval discrepancy

Split a point between the two adjacent lattice locations, including
the right endpoint where the upper location has full weight. Apply
the tent estimate before integrating against the product measure.
-/

@[expose] public section
open Finset MeasureTheory SparseRulers
open Set hiding Ico
noncomputable section

namespace Ruler170.Balanced

def base (s : ℕ) (x : ℝ) := min ⌊(s:ℝ)*x⌋₊ (s-1)
def frac (s : ℕ) (x : ℝ) := min 1 (max 0 ((s:ℝ)*x-base s x))
def weight (s t i : ℕ) (x : ℝ) := interp t (base s x) (frac s x) i

theorem base_bound {s : ℕ} (hs : 0 < s) (x : ℝ) : base s x + 1 ≤ s := by
  unfold base
  omega

theorem frac_mem (s : ℕ) (x : ℝ) : frac s x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem barycentre {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (base s x:ℝ) + frac s x = (s:ℝ)*x := by
  have E : (base s x:ℝ) ≤ s*x :=
    le_trans (Nat.cast_le.mpr (min_le_left ..)) (Nat.floor_le (mul_nonneg (by positivity) hx.1))
  have U : (s:ℝ)*x ≤ base s x + 1 := by
    rcases le_total ⌊(s:ℝ)*x⌋₊ (s-1) with e|e
    · rw [base,min_eq_left e]
      exact (Nat.lt_floor_add_one _).le
    rw [base,min_eq_right e,Nat.cast_sub hs,Nat.cast_one,sub_add_cancel]
    simpa using mul_le_mul_of_nonneg_left hx.2 (show (0:ℝ) ≤ s by positivity)
  rw [frac,max_eq_right (sub_nonneg.mpr E),min_eq_right (by linarith only [U])]
  ring

theorem weight_mem (s t i : ℕ) (x : ℝ) : weight s t i x ∈ Icc (0:ℝ) 1 := by
  constructor
  · rw [← mix_same (frac s x) 0]
    exact mix_mono (frac_mem ..) (bar_zero ..) (bar_zero ..)
  rw [← mix_same (frac s x) 1]
  exact mix_mono (frac_mem ..) (bar_one ..) (bar_one ..)

theorem weight_sum {s : ℕ} (hs : 0 < s) (t : ℕ) (x : ℝ) :
    ∑ i ∈ range (s+t), weight s t i x = t := by
  have B := base_bound hs x
  simp only [weight,interp,mix,sum_add_distrib,← mul_sum,
    bar_sum B,bar_sum (Nat.le_of_succ_le B)]
  ring

theorem weight_error {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i)
    (s t N u v : ℕ) (x : ℝ) :
    -1 ≤ ∑ i ∈ range N, err z (i+u) * weight s t (i+v) x := by
  have E : (∑ i ∈ range N, err z (i+u) * weight s t (i+v) x) =
      mix (frac s x)
        (∑ i ∈ range N, err z (i+u) * bar t (base s x) (i+v))
        (∑ i ∈ range N, err z (i+u) * bar t (base s x+1) (i+v)) := by
    simp only [mix,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold weight interp mix
    ring
  rw [E,← mix_same (frac s x) (-1)]
  exact mix_mono (frac_mem ..) (rectangle_error hz ..) (rectangle_error hz ..)

theorem weight_meas (s t i : ℕ) : Measurable (weight s t i) := by
  have B : Measurable (base s) := by unfold base; fun_prop
  have F : Measurable (frac s) := by unfold frac; fun_prop
  have L : Measurable (fun x => bar t (base s x) i) :=
    (measurable_of_countable (fun a : ℕ => bar t a i)).comp B
  have R : Measurable (fun x => bar t (base s x+1) i) :=
    (measurable_of_countable (fun a : ℕ => bar t (a+1) i)).comp B
  exact ((measurable_const.sub F).mul L).add (F.mul R)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem weight_int (s t i : ℕ) : Integrable (weight s t i) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' (weight_meas s t i).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (weight_mem s t i x).1]
  exact (weight_mem s t i x).2

def w (μ : Measure ℝ) (s t i : ℕ) := ∫ x, weight s t i x ∂μ

omit [IsFiniteMeasure μ] in
theorem w_nonneg (s t i : ℕ) : 0 ≤ w μ s t i :=
  integral_nonneg (fun _ => (weight_mem ..).1)

theorem w_mass {s : ℕ} (hs : 0 < s) (t : ℕ) :
    ∑ i ∈ range (s+t), w μ s t i = (t:ℝ) * μ.real univ := by
  unfold w
  rw [← integral_finsetSum _ (fun i _ => weight_int s t i)]
  simp only [weight_sum hs,integral_const,smul_eq_mul,mul_comm]

theorem w_error {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (s t N u v : ℕ) :
    -μ.real univ ≤ ∑ i ∈ range N, err z (i+u) * w μ s t (i+v) := by
  have H (i : ℕ) (_ : i ∈ range N) : Integrable
      (fun x => err z (i+u) * weight s t (i+v) x) μ := (weight_int ..).const_mul _
  have E := integral_mono (integrable_const (μ := μ) (-1:ℝ))
    (integrable_finsetSum _ H) (fun x => weight_error hz s t N u v x)
  simpa only [integral_finsetSum _ H,integral_const_mul,integral_const,smul_eq_mul,
    mul_neg,mul_one,w] using E

theorem w_lag (hf : Feasible μ) {s t d : ℕ} (ht : 2 ≤ t) (hst : t ≤ s)
    (hd : d+t ≤ s+1) :
    ((t:ℝ)^2-3/2)/s ≤ ∑ i ∈ range (s+t-d), w μ s t i * w μ s t (i+d) := by
  have hs : 0 < s := by omega
  let f (z : ℝ × ℝ) := z.1-z.2
  have F : Measurable f := by unfold f; fun_prop
  have he : volume.restrict (Icc (-1:ℝ) 1) ≤ (μ.prod μ).map f := by
    rw [show (μ.prod μ).map f = _ from Endpoint.difference_map μ]
    exact hf.2
  have hx : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have J (i : ℕ) (_ : i ∈ range (s+t-d)) :
      Integrable (fun z : ℝ × ℝ => weight s t (i+d) z.1 * weight s t i z.2) (μ.prod μ) :=
    (weight_int ..).mul_prod (weight_int ..)
  have lower := (area ht hst hd).trans
    (integral_mono_measure he (Filter.Eventually.of_forall (test_nonneg s t d)) (test_int ..))
  rw [integral_map F.aemeasurable (test_cont s t d).aestronglyMeasurable] at lower
  have I : Integrable (fun z => test s t d (f z)) (μ.prod μ) :=
    (test_int (μ := (μ.prod μ).map f) ..).comp_measurable F
  refine lower.trans ((integral_mono_ae I (integrable_finsetSum _ J) ?_).trans_eq ?_)
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae hx] with z h₁ h₂
    have H := interpolated (a := base s z.2) (base_bound hs z.1) t d
      (frac_mem s z.2) (frac_mem s z.1)
    rw [barycentre hs h₁,barycentre hs h₂,← mul_sub] at H
    simpa only [f,test,weight,mul_comm] using H
  rw [integral_finsetSum _ J]
  apply sum_congr rfl
  intro i _
  rw [integral_prod_mul (weight s t (i+d)) (weight s t i),mul_comm]
  rfl

end Ruler170.Balanced
#print axioms Ruler170.Balanced.w_lag
#print axioms Ruler170.Balanced.w_error
