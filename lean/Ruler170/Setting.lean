module

public import Ruler170.Densities
public import Ruler170.Average

/-!
# The competing measure, the stationary solution and their deviations

The algebra only uses support of the competitor. Domination of length
will be imposed in the payment step, where its exact cost is visible.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open SparseRulers Reduction Ruler170.Dual

structure Setting where
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  support : μ (Icc (0:ℝ) 1)ᶜ = 0
  small : 0 < initial μ
  a : ℝ
  b : ℝ
  h : ℝ → ℝ
  w : ℝ → ℝ
  p : ℝ → ℝ
  sol : Stationary.Solution a b h w
  slope : Stationary.Variation a b h p

attribute [instance] Setting.finite

def interval : X := lift (volume.restrict (Icc (-1:ℝ) 1))

namespace Setting
variable (s : Setting)

def A := initial s.μ
def β := Split.shift s.μ s.a s.b
def γ := gap s.μ s.b
def m := Stationary.mass s.a s.h
def J := s.μ.real (Icc 0 1) - s.m
def z := excessMass s.μ s.b
def D := Split.residual s.μ s.a s.b s.h s.p
def v := ∫ t, s.D t
def H := signed s.h s.sol.1.integrable
def P := signed s.p s.slope.piece.integrable
def G := (1/s.A) • lift ((cross s.μ).restrict (Ioo 0 s.b))
def U := (1/s.A) • lift (clipped s.μ s.b)
def E := (1/s.A) • lift (overflow s.μ s.b)
def R := signed s.D (Split.piece s.small s.sol.1.piece s.slope.piece).integrable
def F := s.a • origin + s.H
def S := s.a • (s.H + flip s.H) + corr s.H s.H - interval
def K := smooth s.μ
def KK := s.K (lift (kernel s.μ))
def T := lift (Split.tailLaw s.μ)

theorem a_pos : 0 < s.A := s.small
theorem b_pos : 0 < s.b := s.sol.1.profile.start
theorem b_le : s.b ≤ 1 := Stationary.axis_one s.sol.1.start

theorem H_lift : s.H = @lift (plus s.h) (Borel.finite s.sol.1.integrable) :=
  positive_eq _ s.sol.1.nonneg

theorem F_lift : s.F = @lift (Profile.measure s.a s.h) s.sol.1.profile.finite := by
  have i := Borel.finite s.sol.1.integrable
  rw [F,H_lift,origin,← scale _ s.sol.1.profile.atom.le]
  exact (lift_sum _ (plus s.h)).symm

theorem U_lift : signed (Split.density s.μ s.b) (Split.bounded s.small s.b).integrable = s.U :=
  clipped_eq s.small s.b

theorem deviation : s.R = s.U - (s.H + s.β • s.P) := by
  rw [← s.U_lift,H,P,← signed_smul,← signed_add,← signed_sub]
  rfl

theorem T_sum : s.T = s.G + s.U + s.E := by
  have E := lift_eq (Split.partition s.μ s.b_pos s.b_le)
  rw [lift_sum,lift_sum] at E
  have h := div_nonneg zero_le_one s.small.le
  refine (scale (cross s.μ) h).trans ?_
  rw [← E,smul_add,smul_add,← add_assoc]
  rfl

theorem total_P : total s.P = -1 := (total_signed _ _).trans (s.slope.total s.sol)
theorem total_H : total s.H = ∫ t, s.h t := total_signed _ _
theorem total_R : total s.R = s.v := total_signed _ _

theorem total_G : total s.G = s.γ := by
  rw [G,total.map_smul,weigh,smul_eq_mul,one_div,inv_mul_eq_div,
    measureReal_restrict_apply_univ,γ,gap_eq]
  rfl

theorem total_E : total s.E = s.z := by
  rw [E,total.map_smul,weigh,smul_eq_mul,one_div,inv_mul_eq_div]
  rfl

theorem mass : s.J = s.v + s.z :=
  Split.discrepancy_mass s.support s.small s.sol s.slope

theorem support_G : ∀ᵐ t ∂(cross s.μ).restrict (Ioo 0 s.b), t ≤ s.b :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ h ↦ h.2.le

theorem support_U : ∀ᵐ t ∂clipped s.μ s.b, s.b ≤ t :=
  ae_mono (clipping s.μ s.b).2 ((ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ h.1)

theorem support_E : ∀ᵐ t ∂overflow s.μ s.b, s.b ≤ t :=
  ae_mono (show overflow s.μ s.b ≤ (cross s.μ).restrict (Icc s.b 1) from Measure.sub_le)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ h ↦ h.1)

end Setting
end Ruler170.Borel
#print axioms Ruler170.Borel.Setting.deviation
#print axioms Ruler170.Borel.Setting.T_sum
