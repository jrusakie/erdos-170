module

public import Ruler170.Window
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Borel functions and the kernel of the free-boundary equation

Uniform bounds in this file hold at every point. In particular evaluation
at the free boundary is legitimate. Autocorrelations are continuous by
L¹ approximation of one factor, even before continuity of a fixed point
has been established.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

/-- Bounded measurable functions with the specified zero extension. -/
structure Piece (s : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ K : ℝ, ∀ t, |f t| ≤ K
  off : ∀ t, t ∉ Icc s 1 → f t = 0

def corr (f g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, f x * g (x+t)

variable {s : ℝ} {f g h : ℝ → ℝ}

theorem Candidate.piece {a : ℝ} (p : Candidate a s f) : Piece s f :=
  ⟨p.measurable,p.bdd,p.off⟩

namespace Piece

theorem zero (s : ℝ) : Piece s 0 :=
  ⟨measurable_const, ⟨0,fun _ ↦ by simp⟩, fun _ _ ↦ rfl⟩

theorem bound (hf : Piece s f) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨K,hK⟩ := hf.bdd
  refine ⟨max K 1, by positivity, fun x ↦ ?_⟩
  rw [Real.norm_eq_abs]
  exact (hK x).trans (le_max_left _ _)

theorem sub (hf : Piece s f) (hg : Piece s g) : Piece s (f-g) := by
  obtain ⟨K,hK⟩ := hf.bdd
  obtain ⟨J,hJ⟩ := hg.bdd
  refine ⟨hf.meas.sub hg.meas,⟨K+J,fun t ↦ ?_⟩,fun t ht ↦ ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hK t) (hJ t))
  · simp [hf.off t ht,hg.off t ht]

theorem add (hf : Piece s f) (hg : Piece s g) : Piece s (f+g) := by
  obtain ⟨K,hK⟩ := hf.bdd
  obtain ⟨J,hJ⟩ := hg.bdd
  refine ⟨hf.meas.add hg.meas,⟨K+J,fun t ↦ ?_⟩,fun t ht ↦ ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hK t) (hJ t))
  · simp [hf.off t ht,hg.off t ht]

theorem smul (hf : Piece s f) (c : ℝ) : Piece s (c • f) := by
  obtain ⟨K,hK⟩ := hf.bdd
  refine ⟨measurable_const.mul hf.meas,⟨|c| * K,fun t ↦ ?_⟩,fun t ht ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hK t) (abs_nonneg c)
  · simp [hf.off t ht]

theorem integrable (hf : Piece s f) : Integrable f := by
  obtain ⟨K,_,hK⟩ := hf.bound
  have H := (integrableOn_const (μ := volume) (s := Icc s 1) (C := K)
    isCompact_Icc.measure_ne_top)
  have hs : Function.support f ⊆ Icc s 1 := fun x hx ↦ by_contra fun e ↦ hx (hf.off x e)
  refine (integrableOn_iff_integrable_of_support_subset hs).mp ?_
  exact Integrable.mono' H hf.meas.aestronglyMeasurable (Eventually.of_forall hK)

theorem product (hf : Piece s f) (hg : Integrable g) (t : ℝ) :
    Integrable (fun x ↦ f x * g (x+t)) := by
  obtain ⟨C,_,hC⟩ := hf.bound
  exact (hg.comp_add_right t).bdd_mul (c := C) hf.meas.aestronglyMeasurable
    (Eventually.of_forall hC)

theorem corr_sub_left (hf : Piece s f) (hg : Piece s g) (hh : Piece s h) (t : ℝ) :
    corr (f-g) h t = corr f h t - corr g h t := by
  unfold corr
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (hf.product hh.integrable _) (hg.product hh.integrable _)]

theorem corr_sub_right (hf : Piece s f) (hg : Piece s g) (hh : Piece s h) (t : ℝ) :
    corr f (g-h) t = corr f g t - corr f h t := by
  unfold corr
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub (hf.product hg.integrable _) (hf.product hh.integrable _)]

theorem expansion (hf : Piece s f) (hg : Piece s g) (t : ℝ) :
    phi (f+g) t = phi f t + corr f g t + corr g f t + phi g t := by
  unfold phi corr
  simp only [Pi.add_apply, add_mul]
  simp only [mul_add]
  have H (k) (hk : Piece s k) : Integrable (fun x ↦ k x * f (x+t) + k x * g (x+t)) :=
    (hk.product hf.integrable t).add (hk.product hg.integrable t)
  rw [integral_add (H f hf) (H g hg),
    integral_add (hf.product hf.integrable _) (hf.product hg.integrable _),
    integral_add (hg.product hf.integrable _) (hg.product hg.integrable _)]
  ring

/-- The factor 0.68 bounds the overlap of the two supports at every active lag. -/
theorem corr_le (hf : Piece s f) (hg : Piece s g) (hs : s ∈ axis)
    {t F G : ℝ} (ht : s ≤ t) (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |g x| ≤ G) :
    |corr f g t| ≤ 0.68 * F * G := by
  have hn := mul_nonneg ((abs_nonneg _).trans (hF 0)) ((abs_nonneg _).trans (hG 0))
  have hi := axis_bounds hs
  unfold corr
  rw [← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc s (1-s)) ?_]
  · have H : ∀ x ∈ Icc s (1-s), ‖f x * g (x+t)‖ ≤ F * G := by
      intro x _
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hF _) (hG _) (abs_nonneg _) ((abs_nonneg _).trans (hF x))
    apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top H).trans
    rw [Real.volume_real_Icc_of_le (by linarith [hi.2])]
    linarith only [mul_le_mul_of_nonneg_left (show 1-s-s ≤ 0.68 by linarith [hi.1]) hn]
  · intro x hx
    by_cases hxs : x < s
    · rw [hf.off x (fun e ↦ hxs.not_ge e.1), zero_mul]
    · have hxt : 1-s < x := lt_of_not_ge fun e ↦ hx ⟨le_of_not_gt hxs,e⟩
      rw [hg.off (x+t) (fun e ↦ by linarith [e.2]), mul_zero]

/-- A uniform modulus is not assumed of either measurable input. -/
theorem continuous_corr (hf : Piece s f) (hg : Integrable g) : Continuous (corr f g) := by
  obtain ⟨K,hp,hK⟩ := hf.bound
  refine Metric.continuous_iff.mpr fun x ε he ↦ ?_
  obtain ⟨u,hc,hε,hu,hi⟩ := hg.exists_hasCompactSupport_integral_sub_le
    (by positivity : 0 < ε/3/K)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hu
  have hcont : Continuous (corr f u) := by
    refine continuous_of_dominated (bound := fun z ↦ ‖f z‖ * C)
      (fun t ↦ (hf.product hi t).aestronglyMeasurable) ?_
      (hf.integrable.norm.mul_const C) ?_
    · intro t
      exact Eventually.of_forall fun z ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · exact Eventually.of_forall fun z ↦ continuous_const.mul (hu.comp (continuous_const.add continuous_id))
  have near (t : ℝ) : dist (corr f g t) (corr f u t) ≤ ε/3 := by
    unfold corr
    rw [dist_eq_norm, ← integral_sub (hf.product hg t) (hf.product hi t)]
    have bd : Integrable (fun z ↦ K * ‖g (z+t) - u (z+t)‖) :=
      (((hg.sub hi).norm).comp_add_right t).const_mul K
    apply (norm_integral_le_of_norm_le bd (Eventually.of_forall fun z ↦ ?_)).trans
    · rw [integral_const_mul, integral_add_right_eq_self (fun z ↦ ‖g z - u z‖) t, mul_comm]
      exact (le_div_iff₀ hp).mp hε
    · rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
  obtain ⟨δ,hd,hδ⟩ := Metric.continuous_iff.mp hcont x (ε/3) (by positivity)
  refine ⟨δ,hd,fun y hy ↦ ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (corr f u y) (corr f u x) _)
  rw [dist_comm (corr f u x) (corr f g x)]
  linarith only [near x,near y,hδ y hy]

theorem continuous_phi (hf : Piece s f) : Continuous (phi f) := hf.continuous_corr hf.integrable

theorem continuous_of_equation {a : ℝ} (hf : Piece s f) (ha : 0 < a)
    (eq : ∀ t ∈ Icc s 1, a*f t + phi f t = 1) : ContinuousOn f (Icc s 1) := by
  have H : Continuous (fun t ↦ (1 - phi f t) / a) :=
    (continuous_const.sub hf.continuous_phi).div_const _
  refine H.continuousOn.congr fun t ht ↦ ?_
  change f t = (1-phi f t)/a
  rw [eq_div_iff ha.ne']
  linarith [eq t ht]

end Piece
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Piece.continuous_of_equation
