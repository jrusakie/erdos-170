module

public import Ruler170.SpillTotals

/-! Exponenciales de los extremos de integración, por defecto y por exceso. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

theorem br500 : Bracket 0.05 1.221401 1.22141 0.818725 0.818732 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br800 : Bracket 0.08 1.377126 1.377135 0.726145 0.72615 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br1600 : Bracket 0.16 1.896479 1.896488 0.52729 0.527293 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br16019 : Bracket 0.16019 1.897921 1.89793 0.526889 0.526893 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br1602 : Bracket 0.1602 1.897997 1.898006 0.526868 0.526872 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br2000 : Bracket 0.2 2.225539 2.225548 0.449327 0.44933 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br2500 : Bracket 0.25 2.71828 2.718289 0.367878 0.36788 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br2700 : Bracket 0.27 2.944678 2.944687 0.339594 0.339596 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br3500 : Bracket 0.35 4.055198 4.055207 0.246596 0.246598 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br4000 : Bracket 0.4 4.953031 4.95304 0.201896 0.201897 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br4600 : Bracket 0.46 6.296537 6.296546 0.158817 0.158818 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br5000 : Bracket 0.5 7.389055 7.389064 0.135335 0.135336 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br5100 : Bracket 0.51 7.690608 7.690617 0.130028 0.130029 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br5500 : Bracket 0.55 9.025012 9.025021 0.110803 0.110804 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br6000 : Bracket 0.6 11.023175 11.023184 0.090717 0.090718 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br7000 : Bracket 0.7 16.444645 16.444654 0.06081 0.060811 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br8500 : Bracket 0.85 29.964099 29.964108 0.033373 0.033374 := by
  apply Bracket.of_approx <;> norm_num [approx]

theorem br10000 : Bracket 1 54.598146 54.598158 0.018315 0.018316 := by
  apply Bracket.of_approx <;> norm_num [approx]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.br16019
#check @Wide.br2700
#check @Wide.br5100
#check @Wide.br10000
#print axioms Wide.br16019
#print axioms Wide.br2700
#print axioms Wide.br5100
#print axioms Wide.br10000
