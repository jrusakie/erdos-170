module

public import Ruler170.Directions

/-!
# Completing the three squares with one common multiplier

The multiplier t is retained until after the sum over the mixture.
This avoids any division by the energy of the residual.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

structure Share where
  r : ℝ
  x : ℝ
  y : ℝ
  base : 0 < r
  first : 0 ≤ x
  second : 0 ≤ y

def gap : Share := ⟨0.010,0.5,0.20,by norm_num,by norm_num,by norm_num⟩
def excess : Share := ⟨0.00894,0.3,0.05,by norm_num,by norm_num,by norm_num⟩

theorem scalar {r : ℝ} (p : 0 < r) (a b t : ℝ) :
    0 ≤ r*a^2 + t*(a*b) + t^2*(b^2/(4*r)) := by
  have E : 0 < 4*r := by positivity
  apply nonneg_of_mul_nonneg_right _ E
  have J : b^2/(4*r)*(4*r) = b^2 := div_mul_cancel₀ _ E.ne'
  linarith only [sq_nonneg (2*r*a+t*b),congrArg (fun u ↦ t^2*u) J]

theorem orthogonal_cost {r : ℝ} (p : 0 < r) (t : ℝ) {f g : ℝ → ℝ}
    (a : Signal f) (b : Signal g) :
    0 ≤ r*Spectral.weight f + t*dot f g + t^2*(Spectral.weight g/(4*r)) := by
  have U := scaled (2*r) a
  have V := scaled t b
  have J := dot_nonneg ((2*r) • f + t • g)
  rw [dot_add (plus U V) U V,symm _ ((2*r) • f),symm _ (t • g),
    dot_add U U V,dot_add V U V,dot_mul,dot_mul,dot_mul,dot_mul,
    mul_dot,mul_dot,mul_dot,mul_dot,symm g f,square,square] at J
  have E : 0 < 4*r := by positivity
  apply nonneg_of_mul_nonneg_right _ E
  have P : Spectral.weight g/(4*r)*(4*r) = Spectral.weight g := div_mul_cancel₀ _ E.ne'
  linarith only [J,congrArg (fun u ↦ t^2*u) P]

namespace Share
variable (p : Share) (A : Axes)

def spend (f : ℝ → ℝ) := p.r*Spectral.weight f + p.x*dot A.u f ^ 2 + p.y*dot A.v f ^ 2

def cost (g : ℝ → ℝ) := dot A.u g ^ 2/(4*(p.r+p.x)) + dot A.v g ^ 2/(4*(p.r+p.y)) +
  Spectral.weight (A.away g)/(4*p.r)

theorem one {f g : ℝ → ℝ} (a : Signal f) (b : Signal g) (t : ℝ) :
    0 ≤ p.spend A f + t*dot f g + t^2*p.cost A g := by
  have H := scalar (add_pos_of_pos_of_nonneg p.base p.first) (dot A.u f) (dot A.u g) t
  have K := scalar (add_pos_of_pos_of_nonneg p.base p.second) (dot A.v f) (dot A.v g) t
  have J := orthogonal_cost p.base t (A.signal a) (A.signal b)
  rw [A.decomposition a b,A.energy a] at J
  unfold spend cost
  linarith only [H,K,J]

end Share
end Ruler170.Shares
#print axioms Ruler170.Shares.Share.one
