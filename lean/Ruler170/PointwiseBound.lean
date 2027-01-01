module

public import Ruler170.OperatorTests
public import Ruler170.BinCertificate

/-!
# Reduction to finite tables, two weighted lists and analytic estimates

For the cluster, use three direct estimates and projected estimates
with a single grid and five Gram tests fixed in advance. For the gap and terminal interval the two
estimates are pointwise. All use
one and the same smoothing law, tilt and allocation of the two projections.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open SparseRulers Reduction Ruler170.Dual

/-- Only the linear inequalities in one of the twelve leaves are required.
No solution, dual multiplier, target value or optimality predicate occurs. -/
def LocalizationTest : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → Feasible μ → (μ.real (Icc 0 1))^2 ≤ 2.43677664 →
    Localization.Located μ ∨ Localization.Located (reflect μ)

theorem localization (k : Branches.Certificate) : LocalizationTest :=
  fun _ _ hf hc ↦ Branches.locate k hf hc

namespace Setting

/-- The nonnegative numbers x,y are the squared projection budgets.
The tests need no choice of orthonormal basis or polarization hypothesis. -/
def Charges (s : Setting) (P : Spectral.Grid) (d : Localization.Data s.a s.b s.μ)
    (w : Corners s) (k : Tilt) (M : Spectral.Factors) (x y : ℝ) : Prop :=
  let u := s.tests d k w
  let q := s.energy k
  0 ≤ x ∧ 0 ≤ y ∧
  s.Estimates d w k M P x y ∧
  u.GapTest q s.fee (0.010*q+0.5*x+0.20*y) ∧
  u.ExcessTest q (0.00894*q+0.3*x+0.05*y)

variable (s : Setting)

theorem certificate (hf : Feasible s.μ) (d : Localization.Data s.a s.b s.μ)
    (l : 0.62660077360 ≤ s.a) (p : Stationary.size s.p ≤ 3) {w : Corners s} {k : Tilt} {x y : ℝ}
    {P : Spectral.Grid} {M : Spectral.Factors} (v : P.Valid) (t : KernelTests k M s.V)
    (m : s.Charges P d w k M x y) : Certificate s.a s.b s.h s.μ := by
  let u := s.tests d k w
  obtain ⟨hx,hy,cb,gb,eb⟩ := m
  have hn := s.norm_nonneg k
  have costs := (s.projected d l t cb).costs v
  have decomp := u.decomposition
  rw [u.charge_eq hf] at decomp
  refine ⟨d.low,d.gap_hi,u.y.val,s.floor,s.fee,s.energy k,x,y,u.B,u.G,u.E,u.multiplier,
    s.regime d,hn,hx,decomp,u.cluster_bound d l hn (u.parts_of_costs d l costs),?_,?_,?_⟩
  · exact u.gap_payment d (by positivity) s.fee_nonneg gb
  · exact u.excess_payment d hn (by positivity) eb
  exact fun hz ↦ s.unsmoothed p (t.zero hz)

end Setting

/-- The global assertion needed in addition to the trial tables and
linear localization. The two corner tests precede smoothing. None of
the three integrated block bounds is an input. -/
def BlockTests : Prop :=
  ∃ (P : Spectral.Grid) (W Y : Test), P.Valid ∧
  ∀ v ∈ Icc (0:ℝ) 0.0000163, ∃ (k : Tilt) (M : Spectral.Factors), KernelTests k M v ∧
  ∀ s : Setting, Feasible s.μ → s.V = v → 0.62660077360 ≤ s.a → s.a ≤ 0.62660077362 →
    0.16 ≤ s.b → s.b ≤ 0.1601971606 →
    ∀ d : Localization.Data s.a s.b s.μ,
      ∃ (w : Corners s) (x y : ℝ), w.W = W ∧ w.Y = Y ∧ s.Charges P d w k M x y

theorem pointwise_local {h v p : ℝ → ℝ} (T : Stationary.Tables h v p)
    (loc : LocalizationTest) (blocks : BlockTests) :
    ∀ a b f w, Stationary.Solution a b f w → Certificates a b f := by
  obtain ⟨P,W,Y,v,blocks⟩ := blocks
  intro a b f w S
  obtain ⟨al,au,bl,bu⟩ := T.narrow S
  obtain ⟨r,R⟩ := (T.variation S.1).exists
  have H (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : Feasible μ) (hc : Localization.Located μ) :
      Certificate a b f μ := by
    obtain ⟨cm,L,hL,t⟩ := hc.bounds
    have d := Localization.from_leaf hf al au bl bu cm hL t
    have hi : 0 < initial μ := lt_of_lt_of_le (by norm_num) d.low
    let s : Setting := ⟨μ,inferInstance,hf.1,hi,a,b,f,w,r,S,R⟩
    obtain ⟨k,M,t,bh⟩ := blocks s.V ⟨Windows.variance_nonneg μ,d.var_le.trans (by norm_num)⟩
    obtain ⟨w₀,x,y,_,_,B⟩ := bh s hf rfl al au bl bu d
    exact s.certificate hf d al ((T.variation_size S.1 R).trans (by norm_num)) v t B
  refine ⟨by linarith only [bl],?_⟩
  intro μ i hf hu
  rcases loc μ i hf hu with direct|rev
  · exact Or.inl (H _ hf direct)
  exact Or.inr (H _ (reflect_feasible hf) rev)

theorem pointwise {h v p : ℝ → ℝ} (T : Stationary.Tables h v p)
    (loc : Branches.Certificate) (blocks : BlockTests) :
    ∀ a b f w, Stationary.Solution a b f w → Certificates a b f :=
  pointwise_local T (localization loc) blocks

end Ruler170.Borel
#print axioms Ruler170.Borel.pointwise
