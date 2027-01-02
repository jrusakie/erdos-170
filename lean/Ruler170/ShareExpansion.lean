module

public import Ruler170.ShareScalars

/-!
# Exact identities at the point being charged

No integration in the gap point or excess point has yet taken place.
The two tests coincide with the integrands in the global identity.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable {s : Setting} (u : Smoothed s) (t : ℝ)

theorem split_gap :
    u.gapTest.val t = psi s u.W u.Y t + termsLeft t u + termsRight t u +
      (slice s.R u.L).val t + s.A * (mean (kernel s.μ) u.L).val t +
      ((right s.G u.g).val t - (right s.G (rising u.W)).val t) := by
  have E : right (lift (kernel s.μ)) u.g =
      mean (kernel s.μ) u.L + s.β • mean (kernel s.μ) u.Y :=
    (Means.add (kernel s.μ) u.L (s.β • u.Y)).trans (congrArg (mean (kernel s.μ) u.L + ·)
      (Means.smul (kernel s.μ) u.Y s.β))
  have A : u.terms.α = s.β - s.γ := rfl
  have Z : u.terms.H = s.H + s.β • s.P := rfl
  have Q : u.rq = u.W - mean (kernel s.μ) u.W := rfl
  rw [Smoothed.gapTest,E]
  simp only [add_val,sub_val,scale_val,fixed_val,Smoothed.fixed_G,
    ← u.read_rr,← u.read_rp,← u.read_rq,at_origin,u.w₂,A,Z,Q,
    Smoothed.g,LinearMap.map_add,LinearMap.map_smul,read_add,read_smul,
    psi,termsLeft,termsRight,Smoothed.rr,Smoothed.rp,Smoothed.rd]
  ring

theorem both_split (x y : X) (f : Test) : both (x+y) f = both x f + both y f := by
  rw [both,both,both,right,right,right,slice_add,slice_add]
  abel

theorem split_excess :
    u.excessTest.val t = first s u.W u.Y t + termsExcess t u + (both s.R u.L).val t +
      ((right s.G u.g).val t - (right s.G u.W).val t) -
      1/2 * (right s.E u.W).val t + (slice s.E u.g).val t := by
  have E : both s.U u.L = both (s.H+s.β • s.P) u.L + both s.R u.L := by
    rw [← both_split]
    exact congrArg (fun x ↦ both x u.L) u.measure.symm
  rw [Smoothed.excessTest,Smoothed.crossTest,E]
  simp only [add_val,sub_val,scale_val,fixed_val,Smoothed.firstTest,first,
    termsExcess,Smoothed.rr,Smoothed.rp,Smoothed.rd]
  ring

end Ruler170.Shares
#print axioms Ruler170.Shares.split_gap
#print axioms Ruler170.Shares.split_excess
