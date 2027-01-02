module

public import Ruler170.RawPacket

/-! Dos exponentes de signo opuesto centrados en el mismo punto de la malla. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

def risePoly : Vec := [617730433318431890795385638747111424, 1235457625809470023758265603588096000, 1235486561768342861548494834892800000, 823502693780171705251339960320000000, 412304968552193718510157824000000000, 163537933265607822692843520000000000, 56984169699136532643840000000000000, 13128735631810363392000000000000000, 6096876506881228800000000000000000, -320550815293440000000000000000000, 534251358822400000000000000000000]

def fallPoly : Vec := [21317052764331425072291616366924922880, -42634093622699439672811896417812480000, 42633987319454703317710679310336000000, -28422088731301571738050599321600000000, 14209010502549962748466298880000000000, -5678519543267927297989017600000000000, 1883760101770158263500800000000000000, -526635863278951464960000000000000000, 121318511663149056000000000000000000, -20804637022412800000000000000000000, 1962701605888000000000000000000000]

theorem rise_eq (x : ℝ) :
    expPoly risePoly x = 0.5217298426 * Wide.approx (2*x-1.12) := by
  norm_num [expPoly,divE,factor,risePoly,Enclose.eval,Wide.approx]
  ring

theorem fall_eq (x : ℝ) :
    expPoly fallPoly x = 1.916700787 * Wide.approx (1.12-2*x) := by
  norm_num [expPoly,divE,factor,fallPoly,Enclose.eval,Wide.approx]
  ring

theorem exp_small {z : ℝ} (e : |z| ≤ 1) :
    |exp z - Wide.approx z| ≤ 0.00000003 ∧ exp z ≤ 2.72 := by
  have H := abs_le.mp (Real.exp_bound e (n := 11) (by decide))
  have L := pow_le_one₀ (abs_nonneg _) e (n := 11)
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  refine ⟨?_,(Real.exp_le_exp.mpr (abs_le.mp e).2).trans ?_⟩
  · rw [abs_le]
    unfold Wide.approx
    constructor <;> linarith only [H.1,H.2,L]
  exact (Wide.approx_exp (by norm_num : (0:ℝ) ≤ 1) le_rfl).2.trans (by norm_num [Wide.approx])

theorem exp_product {a c z : ℝ} (p : |a-c| ≤ 0.0000001) (q : |c| ≤ 2) (e : |z| ≤ 1) :
    |a * exp z - c * Wide.approx z| ≤ 0.0000005 := by
  obtain ⟨H,L⟩ := exp_small e
  rw [show a * exp z - c * Wide.approx z = (a-c)*exp z + c*(exp z-Wide.approx z) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos z)]
  exact (add_le_add (mul_le_mul p L (exp_pos _).le (by norm_num))
    (mul_le_mul q H (abs_nonneg _) (by norm_num))).trans (by norm_num)

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.rise_eq
#check @RawPrice.fall_eq
#check @RawPrice.exp_product
#print axioms RawPrice.rise_eq
#print axioms RawPrice.fall_eq
#print axioms RawPrice.exp_product
