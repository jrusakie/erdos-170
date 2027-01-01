module

public import Ruler170.TracePattern

/-!
# Coarse uniform bounds for the two smooth factors
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

theorem exp_bound {t : ℝ} (p : t ≤ 4) : |exp t| ≤ 81 := by
  rw [abs_of_pos (exp_pos _)]
  have E := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 4
  apply (exp_le_exp.mpr p).trans
  rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact E.trans_eq (by norm_num)

theorem window {x : ℝ} (p : x ∈ mesh) : 0.105 ≤ x ∧ x ≤ 1.0551 := by
  have E : 0.105 ≤ Spectral.origin ∧ Spectral.origin+1416*dx ≤ 1.0551 := by
    norm_num [Spectral.origin,dx,b₀]
  exact ⟨E.1.trans p.1,p.2.trans E.2⟩

theorem range {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    0.21 ≤ x+y ∧ x+y ≤ 2.12 ∧ |x-y| ≤ 1 := by
  have L := window p
  have R := window q
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem exp_mesh {x y b : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) (t : b ≤ 1) :
    |exp (-2*(x+y-2*b))| ≤ 81 :=
  exp_bound (by linarith only [t,(range p q).1])

theorem cosh_mesh {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    |cosh (2*(x-y))| ≤ 81 := by
  have E := abs_le.mp (range p q).2.2
  rw [abs_of_pos (cosh_pos _),cosh_eq]
  have L := (le_abs_self _).trans (exp_bound (show 2*(x-y) ≤ 4 by linarith))
  have R := (le_abs_self _).trans (exp_bound (show -(2*(x-y)) ≤ 4 by linarith))
  linarith only [L,R]

end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.range
