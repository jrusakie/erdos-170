module

public import Ruler170.LowCertificate

/-!
# One source and a uniform line for each variance

The reference functions and the geometry precede the variance. The profiles
are fixed before evaluating the line on any front of that variance.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Wirtinger.Trace.Source
open Ruler170.Borel

def FixedModel (B : Source) : Prop :=
  ∀ a b h w p, Stationary.Solution a b h w → Stationary.Variation a b h p →
    B.Static a b h p

/-- It suffices to check the static estimates on a single solution and variation. -/
theorem fixedModel_iff (B : Source) : B.FixedModel ↔
    ∃ a b h w p, Stationary.Solution a b h w ∧ Stationary.Variation a b h p ∧
      B.Static a b h p := by
  have T := Enclose.verified_residuals.narrow.toTables
  constructor
  · intro m
    obtain ⟨a,b,h,w,S⟩ := T.arc.solve
    obtain ⟨p,V⟩ := (T.variation S.1).exists
    exact ⟨a,b,h,w,p,S,V,m a b h w p S V⟩
  rintro ⟨a,b,h,w,p,S,V,H⟩ a' b' h' w' p' S' V'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := T.arc.unique S S'
  rw [← (T.variation S.1).unique V V']
  exact H

def Static.corners {B : Source} (s : Setting) (m : B.Static s.a s.b s.h s.p) : Corners s :=
  ⟨B.W,B.Y,m.even,m.leftW,m.leftY,m.low,m.high⟩

end Ruler170.Wirtinger.Trace.Source

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

structure LowProgram (B : Source) : Prop where
  geometry : B.plan.LowGeometry
  model : B.FixedModel
  zero : Line B Zero.profiles 0
  families : ∀ v ∈ Ioc (0:ℝ) 0.0000163,
    ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Line B p v

variable {B : Source}

theorem domain_of_corners (s : Setting) (w : Corners s) (first : w.W = B.W)
    (second : w.Y = B.Y) (d : Localization.Data s.a s.b s.μ) :
    Domain B (front s w) := by
  have l := (near_of_arc Enclose.verified_residuals.narrow.toTables.arc s).1
  refine ⟨⟨s.w,s.sol⟩,s.slope,first,second,⟨d.low,d.high⟩,⟨d.gap_lo,d.gap_hi⟩,?_,rfl,?_,
    ⟨probability s.μ,inferInstance,normalized s.small,confined,normalized_law s.small⟩,
    Dual.kernel_even _,Dual.kernel_mass s.small,Dual.kernel_support _,Dual.kernel_moment s.small⟩
  · exact d.total.trans (by norm_num)
  change -0.004679 ≤ s.β ∧ s.β ≤ 0.006212
  exact ⟨by unfold Setting.β Split.shift; linarith only [d.diff_lo,d.gap_lo],
    (abs_le.mp (s.shift_cap d l)).2⟩

theorem Line.low_certificate (g : B.plan.LowGeometry) (m : B.FixedModel)
    {k : Tilt} {p : Profiles k} {v : ℝ} (l : Line B p v) (a : p.Admissible v)
    (s : Setting) (hv : s.V = v) (hf : SparseRulers.Feasible s.μ)
    (d : Localization.Data s.a s.b s.μ) : Dual.Certificate s.a s.b s.h s.μ := by
  have M := m s.a s.b s.h s.w s.p s.sol s.slope
  let w := M.corners s
  obtain ⟨cost,terms⟩ := l (front s w) (domain_of_corners s w rfl rfl d) hv
  have ok : p.Admissible s.V := by rw [hv]; exact a
  exact B.plan.low_certificate g p s w B.axes hf d ok M.order cost.transfer
    M.residual (terms.direct d) M.fit

theorem LowProgram.at_variance (h : LowProgram B) (v : ℝ)
    (hv : v ∈ Icc (0:ℝ) 0.0000163) :
    ∃ (k : Tilt) (p : Profiles k), p.Admissible v ∧ Line B p v := by
  rcases hv.1.eq_or_lt with z|pos
  · subst v
    exact ⟨Zero.tilt,Zero.profiles,Zero.admissible,h.zero⟩
  exact h.families v ⟨pos,hv.2⟩

theorem LowProgram.certificate (h : LowProgram B) (s : Setting)
    (hf : SparseRulers.Feasible s.μ) (d : Localization.Data s.a s.b s.μ) :
    Dual.Certificate s.a s.b s.h s.μ := by
  obtain ⟨k,p,a,l⟩ := h.at_variance s.V
    ⟨Ruler170.Windows.variance_nonneg s.μ,d.var_le.trans (by norm_num)⟩
  exact l.low_certificate h.geometry h.model a s rfl hf d

end Ruler170.Affine

#check @Ruler170.Wirtinger.Trace.Source.fixedModel_iff
#print Ruler170.Affine.Line
#check @Ruler170.Affine.LowProgram.mk
#check @Ruler170.Affine.domain_of_corners
#check @Ruler170.Affine.Line.low_certificate
#check @Ruler170.Affine.LowProgram.at_variance
#check @Ruler170.Affine.LowProgram.certificate
#print axioms Ruler170.Wirtinger.Trace.Source.fixedModel_iff
#print axioms Ruler170.Affine.domain_of_corners
#print axioms Ruler170.Affine.Line.low_certificate
#print axioms Ruler170.Affine.LowProgram.at_variance
#print axioms Ruler170.Affine.LowProgram.certificate
