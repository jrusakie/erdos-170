module

public import Ruler170.PrecisePrice

/-!
# The local estimates with a missing terminal strip

The tests apply to every supported competitor with the listed data,
without a domination condition. This strengthens BlockTests. The proof
below explains the extra conclusion and the cost of the missing strip.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open SparseRulers Reduction Ruler170.Dual Bands

def WideBlocks : Prop :=
  ∃ (P : Spectral.Grid) (W Y : Test), P.Valid ∧
  ∀ v ∈ Icc (0:ℝ) 0.0000163, ∃ (k : Tilt) (M : Spectral.Factors), KernelTests k M v ∧
  ∀ s : Setting, s.V = v → 0.62660077360 ≤ s.a → s.a ≤ 0.62660077362 →
    0.16 ≤ s.b → s.b ≤ 0.1601971606 →
    ∀ d : Localization.Data s.a s.b s.μ,
      ∃ (w : Corners s) (x y : ℝ), w.W = W ∧ w.Y = Y ∧
        s.Charges P d w k M x y ∧ w.Recurrence

theorem WideBlocks.full (h : WideBlocks) : BlockTests := by
  obtain ⟨P,W,Y,g,H⟩ := h
  refine ⟨P,W,Y,g,fun v hv ↦ ?_⟩
  obtain ⟨k,M,c,F⟩ := H v hv
  refine ⟨k,M,c,fun s _ a b e l u d ↦ ?_⟩
  obtain ⟨w,x,y,m,n,r,_⟩ := F s a b e l u d
  exact ⟨w,x,y,m,n,r⟩

namespace Setting
variable (s : Setting)

theorem reserve (d : Localization.Data s.a s.b s.μ)
    (l : 0.62660077360 ≤ s.a) {w : Corners s} {k : Tilt} {x y : ℝ}
    {P : Spectral.Grid} {M : Spectral.Factors} (v : P.Valid) (t : KernelTests k M s.V)
    (m : s.Charges P d w k M x y) :
    let u := s.tests d k w
    0 ≤ u.B + u.G + u.E := by
  let u := s.tests d k w
  obtain ⟨hx,hy,cb,gb,eb⟩ := m
  have hn := s.norm_nonneg k
  have costs := (s.projected d l t cb).costs v
  have cl := u.cluster_bound d l hn (u.parts_of_costs d l costs)
  have hm : ((cross s.μ).restrict (Ioo 0 s.b)).real univ = s.A*s.γ := by
    rw [measureReal_restrict_apply_univ,Setting.A,Setting.γ,gap_eq,mul_div_cancel₀ _ s.small.ne']
  have hu : s.γ ≤ 0.004416 := d.gap_hi
  have gp := Translation.gap s.a_pos hm hu (u.gap_payment d (by positivity) s.fee_nonneg gb)
  have ep := Translation.excess s.a_pos (u.excess_payment d hn (by positivity) eb)
  change -5.70*s.fee*s.V ≤ u.G + s.γ*s.energy k + _ at gp
  have q := Assembly.reserve (G := u.G) (E := u.E) (s.regime d) hu hn cl
    (by linarith only [gp]) (by linarith only [ep])
  have hv : 0 ≤ s.V := Windows.variance_nonneg _
  have hα : 0 ≤ (if s.V = 0 then 1.906*s.β^2 else (0:ℝ)) := by split <;> positivity
  exact le_trans (by positivity) q

theorem floor_loss {w c z : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (h : 0 ≤ w-c + (w-c)^2/(2*c) + z) : c ≤ w + 2*z := by
  by_cases le : c ≤ w
  · linarith
  have p : (w-c)^2/(2*c) ≤ (c-w)/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*c)]
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr (le_of_not_ge le))]
  linarith

theorem compare {h₀ v₀ p₀ : ℝ → ℝ} (T : Stationary.Tables h₀ v₀ p₀)
    (h : WideBlocks) (d : Localization.Data s.a s.b s.μ)
    (l : 0.62660077360 ≤ s.a) (a : s.a ≤ 0.62660077362)
    (e : 0.16 ≤ s.b) (b : s.b ≤ 0.1601971606) {r : ℝ} (guard : Guard s.μ r) :
    s.m ≤ s.μ.real (Icc 0 1) + 40*(1-r) := by
  obtain ⟨P,W,Y,g,H⟩ := h
  obtain ⟨k,M,c,F⟩ := H s.V ⟨Windows.variance_nonneg _,d.var_le.trans (by norm_num)⟩
  obtain ⟨w,x,y,_,_,m,rule⟩ := F s rfl l a e b d
  have Z := s.reserve d l g c m
  have cap := w.price T d k rule
  have Q := (s.tests d k w).allowance guard cap
  have hp : 0 < s.m := Reduction.mass_pos s.sol.1.profile
  have nh : 0 ≤ s.z^2/(2*s.m) := by positivity
  have B : 0 ≤ s.J + s.J^2/(2*s.m) + 20*(1-r) := le_trans (add_nonneg Z nh) Q
  have n : 0 ≤ 20*(1-r) := mul_nonneg (by norm_num) (sub_nonneg.mpr guard.hi)
  have R := floor_loss hp (measureReal_nonneg (μ := s.μ) (s := Icc 0 1)) n B
  linarith only [R]

end Setting
end Ruler170.Borel

#print axioms Ruler170.Borel.WideBlocks.full
#print axioms Ruler170.Borel.Setting.compare
