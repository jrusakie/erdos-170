module

public import Profiles.Classification
public import Profiles.NoRoot
public import Profiles.OnRulers
public import Profiles.Angle

/-!
# A single family of genuine difference bases and its circle obstruction

The two identities on the circle have the scale of counting measures
divided by √n, before probability normalization.
-/
@[expose] public section
open Filter MeasureTheory Erdos170 SparseRulers.Profiles
open scoped Topology Real
namespace Ruler170.Example
open Ruler170.Pairs

theorem counterexample :
    ∃ A : ℕ → Finset ℕ, (∀ n, A n ∈ PerfectRulersLengthN n) ∧
      Tendsto (fun n ↦ empirical n (A n)) atTop (𝓝 law) ∧
      Tendsto (fun n ↦ ((A n).card:ℝ)^2/n) atTop
        (𝓝 (100026821798281/40960000000000:ℝ)) ∧
      ∀ θ : ℝ, BestAngle θ →
        let p := 2*π/θ
        (∀ᶠ n in atTop, ((A n).card:ℝ)^2 ≤ (2-2*Real.sin θ/θ+77/10000)*n) ∧
        Tendsto (fun n ↦ (empirical n (A n)).normalize.map (wind p)) atTop
          (𝓝 (law.normalize.map (wind p))) ∧
        ∃ σ : Measure (AddCircle p), σ + reference p = diff (pushed p) ∧
          ∀ ρ : Measure (AddCircle p), ρ ≤ pushed p → diff ρ ≠ σ := by
  obtain ⟨A,hA,h⟩ := (profiles law).mp admissible
  have hc : Tendsto (fun n ↦ ((A n).card:ℝ)^2/n) atTop
        (𝓝 (100026821798281/40960000000000:ℝ)) := by
    have hh := (mass_limit h).pow 2
    rw [law_mass,show (10001341/6400000:ℝ)^2=100026821798281/40960000000000 by norm_num] at hh
    exact hh.congr fun i ↦ by rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine ⟨A,hA,h,hc,fun θ hθ ↦ ?_⟩
  have hpos := Real.pi_pos.trans_le hθ.1.1
  have hp : 1+width < 2*π/θ := by
    rw [lt_div_iff₀ hpos]
    unfold width
    linarith [hθ.1.2,Real.pi_pos]
  refine ⟨?_,normalized (wind_cont _) h,obstruction hp⟩
  filter_upwards [hc.eventually_lt_const (angle_margin hθ),eventually_gt_atTop 0] with n hh hn
  exact ((div_lt_iff₀ (by positivity)).mp hh).le

end Ruler170.Example
#print axioms Ruler170.Example.counterexample
