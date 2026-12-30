module

public import Ruler170.Tilt
public import Ruler170.LocalRows

/-!
# Energy, including the zero-variance case

For the mixtures in the paper the inner pairing is the weighted sum of
squared norms. Taking its absolute value makes the reduction valid even
without assuming a factorization. It has no effect on those mixtures.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual Reduction

namespace Setting
variable (s : Setting)

def V := variance s.μ
def energy (k : Tilt) := |read (mean k.H s.sourceTest) s.R|

theorem norm_nonneg (k : Tilt) : 0 ≤ s.energy k := abs_nonneg _

theorem residual_sq : Integrable (fun t ↦ s.D t ^ 2) := by
  have E := s.piece.pair_int s.piece.integrable
  simpa only [pow_two] using E

theorem raw_bound : 0.055 * (∫ t, s.D t ^ 2) ≤ read s.sourceTest s.R := by
  have e : read s.sourceTest s.R = ∫ t, s.D t * s.sourceTest.val t :=
    signed_read s.D s.piece.integrable _
  rw [e,← integral_const_mul]
  refine integral_mono (s.residual_sq.const_mul _) (product s.piece.integrable s.sourceTest) ?_
  intro t
  change 0.055 * s.D t ^ 2 ≤ s.D t * (weight s.b t * s.D t)
  by_cases ht : t ∈ Icc s.b 1
  · have h := weight_mono s.b ht.1
    have e : weight s.b s.b = 0.055 := by simp [weight]
    rw [e] at h
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (s.D t))]
  rw [s.piece.off t ht]
  norm_num

theorem unsmoothed (p : Stationary.size s.p ≤ 3) {k : Tilt} (e : k.H = dirac 0) :
    Unsmoothed s.a s.b s.h s.μ (s.energy k) := by
  refine ⟨s.p,s.D,s.slope.piece.integrable,p,s.piece.integrable,s.residual_sq,?_,
    fun _ hs _ ↦ Split.reconstruction _ _ _ _ _ hs⟩
  have v : mean k.H s.sourceTest = s.sourceTest := by
    have r := lift_eq e
    unfold mean right
    rw [r]
    exact mean_at_zero _
  rw [energy,v]
  exact s.raw_bound.trans (le_abs_self _)

def fee : ℝ := if Assembly.cut 358 ≤ s.V then 0.00044696 else 0.00021847

def floor : ℝ :=
  if s.V = 0 then 1.906 * s.β^2
  else if Assembly.cut 358 ≤ s.V then 0.3042 * s.V
  else if s.V ≤ Assembly.cut 20000 then 0.250501*s.V
  else 0.2086*s.V

theorem fee_nonneg : 0 ≤ s.fee := by unfold fee; split <;> norm_num

theorem regime (d : Localization.Data s.a s.b s.μ) :
    Assembly.row s.V s.β s.floor s.fee := by
  have hl : 0 ≤ s.V := Windows.variance_nonneg _
  have hu : s.V ≤ 0.0000163 := d.var_le.trans (by norm_num)
  rw [Assembly.row,floor,fee]
  by_cases hz : s.V = 0
  · left
    exact ⟨hz,by rw [ite_eq_left hz]⟩
  rw [ite_eq_right hz]
  by_cases hc : Assembly.cut 358 ≤ s.V
  · exact Or.inr (Or.inl ⟨hc,hu,by rw [ite_eq_left hc],by rw [ite_eq_left hc]⟩)
  rw [ite_eq_right hc,ite_eq_right hc]
  right; right
  rcases le_or_gt s.V (Assembly.cut 20000) with i|i
  · right
    exact ⟨lt_of_le_of_ne hl (Ne.symm hz),i,by rw [ite_eq_left i],le_rfl⟩
  left
  exact ⟨(Assembly.endpoints.2.1.trans i).le,le_of_not_ge hc,
    by rw [ite_eq_right i.not_ge],le_rfl⟩

theorem lo (d : Localization.Data s.a s.b s.μ) : 0.6219 ≤ s.A :=
  le_trans (by norm_num) d.low

theorem low_beta (d : Localization.Data s.a s.b s.μ) : -0.0048 ≤ s.β := by
  unfold β Split.shift
  linarith only [d.diff_lo,d.gap_lo]

theorem high_beta (d : Localization.Data s.a s.b s.μ) : s.β ≤ 0.0089 := by
  unfold β Split.shift
  linarith only [d.diff_hi,d.gap_hi]

def tests (d : Localization.Data s.a s.b s.μ) (k : Tilt) (w : Corners s) :=
  k.smooth w (s.lo d) (s.low_beta d) (s.high_beta d)

end Setting
end Ruler170.Borel
#print axioms Ruler170.Borel.Setting.unsmoothed
#print axioms Ruler170.Borel.Setting.regime
