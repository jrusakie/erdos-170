module

public import Ruler170.SpillWaveSums

/-! Energías de la función perturbada por monotonía del perfil principal. -/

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

open Enclose Exact.Short Stationary Stationary.Solution

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem shape_line {a b c y : ℝ} (j : u.h y ≤ c)
    (e : b ≤ y) (q : y ≤ 1) : Boxed u.shape a b (c+0.033) := by
  intro z hz
  obtain ⟨w,S⟩ := d.stationary
  have P := mul_le_mul (beta_cap d) (S.p_top d.variation z) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at P
  have H := S.1.monotone (show z ∈ Iic 1 from hz.2.trans (e.trans q)) q (hz.2.trans e)
  change |u.h z+u.β*u.p z| ≤ _
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg (S.1.nonneg _)]
  linarith only [H,j,P]

theorem shape1600 : Boxed u.shape 0 0.16 0 := by
  intro x hx
  rw [(ref_piece u).off x (fun i ↦ by linarith only [i.1,hx.2,(begin_bound d).1]),abs_zero]

theorem shape3000 : Boxed u.shape 0.16 0.3 0.503 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := shape_line d (a := 0.16) (b := 0.3) (y := 0.3) S.h_five.2.2.2.2
    (by norm_num) (by norm_num)
  norm_num at H ⊢
  exact H

theorem shape4000 : Boxed u.shape 0.3 0.4 0.843 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := shape_line d (a := 0.3) (b := 0.4) (y := 0.4) S.h_five.2.2.2.1
    (by norm_num) (by norm_num)
  norm_num at H ⊢
  exact H

theorem shape4600 : Boxed u.shape 0.4 0.46 1.153 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := shape_line d (a := 0.4) (b := 0.46) (y := 0.5) S.h_five.2.2.1
    (by norm_num) (by norm_num)
  norm_num at H ⊢
  exact H

theorem shape5000 : Boxed u.shape 0.46 0.5 1.153 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := shape_line d (a := 0.46) (b := 0.5) (y := 0.5) S.h_five.2.2.1
    (by norm_num) (by norm_num)
  norm_num at H ⊢
  exact H

theorem shape6000 : Boxed u.shape 0.5 0.6 1.393 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := shape_line d (a := 0.5) (b := 0.6) (y := 0.6) S.h_five.2.1
    (by norm_num) (by norm_num)
  norm_num at H ⊢
  exact H

theorem shape7000 : Boxed u.shape 0.6 0.7 1.553 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := shape_line d (a := 0.6) (b := 0.7) (y := 0.7) S.h_five.1
    (by norm_num) (by norm_num)
  norm_num at H ⊢
  exact H

theorem shape10000 : Boxed u.shape 0.7 1 1.633 := by
  obtain ⟨w,S⟩ := d.stationary
  have H := shape_line d (a := 0.7) (b := 1) (y := 1) (S.h_top 1)
    (by norm_num) (by norm_num)
  norm_num at H ⊢
  exact H

theorem shape_totals1600 : Totals u.shape 0.16 0.000001 0.000001 :=
  (Totals.start _).step br0 br1600 (shape1600 d) (by norm_num) (by norm_num) (by norm_num)

theorem shape_totals3000 : Totals u.shape 0.3 0.360199 0.057209 :=
  (shape_totals1600 d).step br1600 br3000 (shape3000 d) (by norm_num) (by norm_num) (by norm_num)

theorem shape_totals4000 : Totals u.shape 0.4 1.520648 0.127781 :=
  (shape_totals3000 d).step br3000 br4000 (shape4000 d) (by norm_num) (by norm_num) (by norm_num)

theorem shape_totals4600 : Totals u.shape 0.46 3.30673 0.185053 :=
  (shape_totals4000 d).step br4000 br4600 (shape4600 d) (by norm_num) (by norm_num) (by norm_num)

theorem shape_totals5000 : Totals u.shape 0.5 4.759147 0.216273 :=
  (shape_totals4600 d).step br4600 br5000 (shape5000 d) (by norm_num) (by norm_num) (by norm_num)

theorem shape_totals6000 : Totals u.shape 0.6 11.81099 0.302855 :=
  (shape_totals5000 d).step br5000 br6000 (shape6000 d) (by norm_num) (by norm_num) (by norm_num)

theorem shape_totals7000 : Totals u.shape 0.7 24.886563 0.374989 :=
  (shape_totals6000 d).step br6000 br7000 (shape7000 d) (by norm_num) (by norm_num) (by norm_num)

theorem shape_totals10000 : Totals u.shape 1 126.630118 0.488314 :=
  (shape_totals7000 d).step br7000 br10000 (shape10000 d) (by norm_num) (by norm_num) (by norm_num)

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.shape_totals3000
#check @Wide.shape_totals4600
#check @Wide.shape_totals10000
#print axioms Wide.shape_totals3000
#print axioms Wide.shape_totals4600
#print axioms Wide.shape_totals10000
