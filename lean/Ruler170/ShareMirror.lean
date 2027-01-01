module

public import Ruler170.ShareLag

/-!
# Reflecting the second occurrence of the residual

The underlying profiles may be signed. Both their positive and
negative measures are taken even, before exponential tilting.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

def residual (s : Setting) : Test := ⟨s.D,⟨s.piece.meas,s.piece.bdd⟩⟩

theorem flip_spread (μ : Measure ℝ) [IsFiniteMeasure μ] (a : μ.map Neg.neg = μ)
    (t x : ℝ) (f : Test) :
    spread μ (mirrorAt t f).val x = spread μ f.val (t-x) := by
  have E := congrArg (fun q : Test ↦ q.val x)
    ((Means.translate μ (rev f) t).trans
      (congrArg (shift t) (Means.reflect μ f a)))
  change (mean μ (mirrorAt t f)).val x = (mirrorAt t (mean μ f)).val x at E
  rw [mean_apply,mirrorAt_apply,mean_apply] at E
  exact E

theorem ratio (b t x : ℝ) :
    √(Borel.weight b x) =
      exp (2*(x-(t-x))) * √(Borel.weight b (t-x)) := by
  rw [show (2:ℝ)*(x-(t-x)) = -2*((t-x)-x) by ring,← root_shift,sub_sub_cancel]

namespace Profiles
variable {k : Tilt} (p : Profiles k) (s : Setting)

def Even : Prop := ∀ i, (p.N i).pos.map Neg.neg = (p.N i).pos ∧
  (p.N i).neg.map Neg.neg = (p.N i).neg

theorem reflect_factor (h : p.Even) (i : Fin 2) (t x : ℝ) (f : Test) :
    (p.N i).apply (mirrorAt t f).val x = (p.N i).apply f.val (t-x) := by
  simp only [Factor.apply,Pi.sub_apply,flip_spread _ (h i).1,flip_spread _ (h i).2]

theorem reflected_dot (h : p.Even) (i : Fin 2) (t x : ℝ) :
    s.components p.T i x * p.high s (mirrorAt t (residual s)) i x =
      exp (2*(x-(t-x))) * (s.components p.T i x * s.components p.T i (t-x)) := by
  by_cases a : x ∈ interval s p.width
  · rw [high,indicator_of_mem a,p.reflect_factor h,ratio s.b t x,p.first s i (t-x)]
    change _ * (_ * (p.N i).apply s.D _) = _
    ring
  rw [p.confined_to s i a,zero_mul,zero_mul,mul_zero]

theorem reflected_pair (t : ℝ) :
    (right s.R (mean k.H s.sourceTest)).val t =
      pairing (s.components p.T) (p.high s (mirrorAt t (residual s))) := by
  have e : Integrable (residual s).val := s.piece.integrable
  rw [p.upper_sum,second_at _ _ e]
  rfl

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.reflected_dot
