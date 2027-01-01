module

public import Ruler170.TapGrid

/-! Dos pasos exponenciales con recintos demostrados por Taylor. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

def upSeed : ℤ := 100134243834698869316352446
def downSeed : ℤ := 99865936137770732661190719

structure Seed (q : ℤ) (x : ℝ) : Prop where
  step : x ≤ 0.0014
  pos : (0:ℝ) ≤ q
  upper : (q:ℝ)/scale ≤ exp 0.0014
  accurate : |(q:ℝ) - scale * exp x| ≤ 100

theorem up_ok : Seed upSeed (2*dx) := by
  refine ⟨by norm_num [dx,b₀],by norm_num [upSeed],?_,?_⟩
  · exact le_trans (by norm_num [upSeed,scale]) (Real.add_one_le_exp 0.0014)
  have E := abs_le.mp (Real.exp_bound (x := 2*dx) (by norm_num [dx,b₀]) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,dx,b₀] at E
  norm_num [abs_le,upSeed,scale,dx,b₀]
  constructor <;> linarith only [E.1,E.2]

theorem down_ok : Seed downSeed (-2*dx) := by
  refine ⟨by norm_num [dx,b₀],by norm_num [downSeed],?_,?_⟩
  · exact le_trans (by norm_num [downSeed,scale]) (Real.add_one_le_exp 0.0014)
  have E := abs_le.mp (Real.exp_bound (x := -2*dx) (by norm_num [dx,b₀]) (n := 8) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial,dx,b₀] at E
  norm_num [abs_le,downSeed,scale,dx,b₀]
  constructor <;> linarith only [E.1,E.2]

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.up_ok
#check @Cubic.down_ok
#print axioms Cubic.up_ok
#print axioms Cubic.down_ok
