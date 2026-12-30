module

public import Ruler170.TraceErrors

/-!
# The approximation error away from the narrow strips
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

namespace Errors
variable {A : Plan} {c : Recipe} {a r x y : ℝ} (e : Errors A c r) (t : Near c.b)

include e

theorem col (p : x ∈ mesh) (q : y ∈ mesh) :
    |secondary c r (x+y)*cosh (2*(x-y)) - A.column r x y| ≤ 1e-12 := by
  obtain ⟨l,h,_⟩ := range p q
  rw [Plan.column,← sub_mul,abs_mul]
  exact (mul_le_mul (e.line _ ⟨l,h⟩) (cosh_mesh p q) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

include t

theorem scaled {s : ℝ} (h : |s| ≤ 1) (u : Off s) :
    |primary c r s * exp (4*(c.b-b₀)) - A.diff r s| ≤ 2e-14 := by
  rw [show primary c r s * exp (4*(c.b-b₀)) - A.diff r s =
    primary c r s * (exp (4*(c.b-b₀))-1) + (primary c r s - A.diff r s) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul (e.bound h).1 t.smooth (abs_nonneg _) (by norm_num))
    (e.outside h u)).trans (by norm_num)

theorem direction (p : x ∈ mesh) (q : y ∈ mesh) (u : Off (x-y)) :
    |primary c r (x-y)*exp (-2*(x+y-2*c.b)) - A.row r x y| ≤ 2e-12 := by
  rw [Plan.row,show -2*(x+y-2*c.b) = 4*(c.b-b₀) + -2*(x+y-2*b₀) by ring,
    exp_add,← mul_assoc,← sub_mul,abs_mul]
  exact (mul_le_mul (e.scaled t (range p q).2.2 u) (exp_mesh p q Pair.small.le)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem away (p : x ∈ mesh) (q : y ∈ mesh) (u : Off (x-y)) :
    |truth c a r x y - A.raw a r x y| ≤ 1e-11 := by
  rw [truth,Plan.raw,t.pair u,add_sub_add_right_eq_sub,add_sub_add_comm]
  exact (abs_add_le ..).trans
    ((add_le_add (e.direction t p q u) (e.col p q)).trans (by norm_num))

end Errors
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Errors.away
