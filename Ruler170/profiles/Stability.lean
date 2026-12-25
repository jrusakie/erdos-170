module

public import Profiles.ZoomTests
import all Profiles.Empirical
import all AllSpans

/-! # Growth of the span preserves weak convergence -/
@[expose] public section
open Filter MeasureTheory
open scoped Topology Classical
namespace SparseRulers.Profiles

theorem avg_limit {μ : FiniteMeasure ℝ} {ν : ℕ → FiniteMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 μ)) (f : Test) :
    Tendsto (fun n ↦ avg f (ν n)) atTop (𝓝 (avg f μ)) := by
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨f.fn,f.cont⟩ 1 (fun x y ↦ by
      change dist (f.fn x) (f.fn y) ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [(f.bounds x).1,(f.bounds x).2,(f.bounds y).1,(f.bounds y).2])
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h g

theorem weak_of_tests {μ : FiniteMeasure ℝ} {ν : ℕ → FiniteMeasure ℝ}
    (h : ∀ f : Test, Tendsto (fun n ↦ avg f (ν n)) atTop (𝓝 (avg f μ))) :
    Tendsto ν atTop (𝓝 μ) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun g ↦ ?_)
  obtain ⟨f,C,hg⟩ := affine g
  simp_rw [hg]
  exact ((h f).const_mul (2*C)).sub ((h one).const_mul C)

theorem keep_limit : Tendsto keep atTop (𝓝 1) := by
  simpa only [keep,Real.sqrt_one] using! (tendsto_natCast_div_add_atTop (3:ℝ)).sqrt

theorem zoom_converges {μ : FiniteMeasure ℝ} {s : ℕ → ℕ} {A B : ℕ → Finset ℕ}
    (hs : Tendsto s atTop atTop) (ha : ∀ i, 0 < s i ∧ IsRuler (s i) (A i))
    (hw : Tendsto (fun i ↦ empirical (s i) (A i)) atTop (𝓝 μ))
    (hz : ∀ᶠ n in atTop, Zoom (s n) n (A n) (B n)) :
    Tendsto (fun n ↦ empirical n (B n)) atTop (𝓝 μ) := by
  let ν (n : ℕ) := empirical n (B n)
  have high (x : ℝ) (hx : wt μ < x) : ∀ᶠ n in atTop, wt (ν n) < x := by
    have hh := (avg_limit hw one).add ((Reference.sqrt_grows.const_div_atTop 7).comp hs)
    rw [add_zero,one_avg] at hh
    filter_upwards [hh.eventually_lt_const hx,hz] with n hn hzn
    simp only [Function.comp_apply,one_avg,wt,empirical_mass,←add_div] at hn
    simp only [ν,wt,empirical_mass]
    exact hzn.2.1.trans_lt hn
  have low (f : Test) (x : ℝ) (hx : x < avg f μ) :
      ∀ᶠ n in atTop, x < avg f (ν n) := by
    have hM : 0 < wt μ+1 := by unfold wt; positivity
    obtain ⟨σ,hσ,hgap⟩ := exists_between (div_pos (sub_pos.mpr hx) hM)
    have hgap' := (lt_div_iff₀ hM).mp hgap
    obtain ⟨η,hη,hh⟩ := common {f} hσ
    have ht := (keep_limit.comp hs).mul (avg_limit hw f)
    rw [one_mul] at ht
    have hδ := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).comp hs
    filter_upwards [hz,eventually_gt_atTop 0,hδ.eventually_lt_const hη,
      ht.eventually_const_lt (show x+σ*(wt μ+1) < avg f μ by linarith only [hgap']),
      high _ (lt_add_one (wt μ))] with n hzn hn hfit h1 h2
    have hmove := moved (ha n).1 hn (ha n).2 hzn hσ (show 3/(s n:ℝ) < η from hfit)
      (hh f (Finset.mem_singleton_self _))
    have step : x+σ*(wt μ+1) < avg f (ν n) + σ*wt (ν n) := h1.trans_le hmove
    linarith only [step,mul_lt_mul_of_pos_left h2 hσ]
  apply weak_of_tests
  intro f
  refine tendsto_order.mpr ⟨low f,?_⟩
  intro x hx
  obtain ⟨e,he,hsmall⟩ := exists_between (half_pos (sub_pos.mpr hx))
  filter_upwards [low f.flip (avg f.flip μ-e) (sub_lt_self _ he),
    high _ (lt_add_of_pos_right (wt μ) he)] with n h1 h2
  rw [flip_avg,flip_avg] at h1
  change avg f (ν n) < x
  linarith only [h1,h2,hsmall]

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.zoom_converges
