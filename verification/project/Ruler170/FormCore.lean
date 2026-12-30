module

public import Ruler170.FormFilter

/-!
# Mass, fixed and response contributions

The constant part follows from the same difference identity by
testing against one. Only the aggregate normalization of the
positive measure K is needed, even for signed profiles.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def core (s : Setting) (W F : ℝ → ℝ) :=
  -differenceForm s.b W F/2 + differenceForm s.b (fun _ ↦ 1) F/(2*s.m) +
    lineForm s.b s.h F

def slope (s : Setting) (Y F : ℝ → ℝ) :=
  lineForm s.b s.p F + differenceForm s.b Y F

variable {k : Tilt} (p : Profiles k) (s : Setting) (w : Corners s)
    (d : Localization.Data s.a s.b s.μ)

theorem constant_sum :
    s.v^2 = ∑ i, differenceForm s.b (fun _ ↦ 1) (s.components p.T i) := by
  have E := difference_sum p s (fixed 1)
  have e : slice s.R (fixed 1) = fixed s.v := by
    apply Subtype.ext
    funext x
    rw [← left_read,show shift x (fixed 1) = fixed 1 by rfl,read_fixed,s.total_R,one_mul]
    rfl
  rw [Means.constant,← read_left,e,read_fixed,s.total_R] at E
  exact (sq _).trans E

theorem fixed_sum (a : p.Even) :
    (s.tests d k w).fixedForm = ∑ i, core s w.W.val (s.components p.T i) := by
  let h : Test := ⟨s.h,⟨s.sol.1.piece.meas,s.sol.1.piece.bdd⟩⟩
  have b : Integrable h.val := s.sol.1.integrable
  have e : s.H = signed h.val b := rfl
  change -read (mean k.K w.W) (corr s.R s.R)/2 + s.v^2/(2*s.m) +
      read (mean k.H s.sourceTest) (corr s.R s.H) = _
  rw [difference_sum p s,constant_sum p s,e,line_sum p s a h b]
  simp only [core,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_neg_distrib]
  rfl

theorem slope_sum (a : p.Even) :
    (s.tests d k w).slopeForm = ∑ i, slope s w.Y.val (s.components p.T i) := by
  let h : Test := ⟨s.p,⟨s.slope.piece.meas,s.slope.piece.bdd⟩⟩
  have b : Integrable h.val := s.slope.piece.integrable
  have e : s.P = signed h.val b := rfl
  change read (mean k.H s.sourceTest) (corr s.R s.P) +
      read (mean k.K w.Y) (corr s.R s.R) = _
  rw [e,line_sum p s a h b,difference_sum p s]
  simp only [slope,Finset.sum_add_distrib]
  rfl

end Ruler170.Forms
#print axioms Ruler170.Forms.fixed_sum
