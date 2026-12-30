module

public import Ruler170.TinyRim

/-! Cotas unilaterales del perfil y de su autocorrelación en la cola. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
open Strip
namespace Tiny

theorem Rim.signed {r : Rim} {p : Sheet} {Z : ℕ} {s k : ℤ}
    (j : p.Sound) (q : r.valid p Z s k = true) (b : r.pos = true)
    (e : |(s:ℝ)| = 1) (h : 0 < (Z:ℝ)) {x : ℝ} (u : (Z:ℝ) ≤ x) :
    0 ≤ (s:ℝ)*(π*x^4*p.image x - k) := by
  have P := r.bound p Z s k q b h u
  let z := phase x 1*Strip.edge (handle x) (jet p.right)
  have V : |(s:ℝ)*z.re| ≤ ‖Strip.edge (handle x) (jet p.right)‖ := by
    rw [abs_mul,e,one_mul]
    simpa only [z,norm_mul,phase_norm,one_mul] using Complex.abs_re_le_norm z
  have E := p.value j (h.trans_le u)
  have T := mul_le_mul_of_nonneg_left (abs_le.mp V).1 (show 0 ≤ x^4 by positivity)
  unfold z at T
  apply nonneg_of_mul_nonneg_right _ j.dpos
  linear_combination P + T - (s:ℝ)*x^4*E

theorem Sheet.squared {p u : Sheet} (q : equal (code p.main*code p.main) (code u.main) = true)
    (d : p.d^2 = u.d) (t : ℝ) :
    u.profile t = (p.profile t)^2 := by
  change eval u.main t / u.d = (eval p.main t / p.d)^2
  rw [← ((rep t p.main).times (rep t p.main)).eq (rep t u.main) q,← d,Int.cast_pow,div_pow,pow_two (eval p.main t)]

end Tiny

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Tiny.Rim.signed
#check @Ruler170.FinitePoly.Tiny.Sheet.squared
#print axioms Ruler170.FinitePoly.Tiny.Rim.signed
#print axioms Ruler170.FinitePoly.Tiny.Sheet.squared
