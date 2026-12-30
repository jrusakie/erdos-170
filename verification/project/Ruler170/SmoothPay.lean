module

public import Ruler170.SmoothFlux

/-! Radios para las dos bandas de error y para la tolerancia de redondeo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

theorem left_box {b : ℝ} (h : b ≤ 0.1602) : Size (Wide.left b outTest) 41 := by
  refine ⟨Wide.left_signal _ _,by norm_num,(Wide.left_price h outTest).trans ?_⟩
  have H0 := on_segment (f := outTest) (a := 0.05) (b := 0.10) (c := 0) (k := -4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [outTest,outer]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  have H1 := on_segment (f := outTest) (a := 0.10) (b := 0.21) (c := 10.1) (k := -4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [outTest,outer]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  have H2 := on_segment (f := outTest) (a := 0.21) (b := 0.35) (c := 18) (k := -4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [outTest,outer]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  have H3 := on_segment (f := outTest) (a := 0.35) (b := 0.6) (c := 24) (k := -4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [outTest,outer]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  have H4 := on_segment (f := outTest) (a := 0.6) (b := 1.11) (c := 14.5) (k := -4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [outTest,outer]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  rw [Wide.weighted,← Wide.flux_sub]
  linarith only [H0,H1,H2,H3,H4,br10.down.2,br21.down.2,Wide.br3500.down.2,
    Wide.br6000.down.1,exp_pos (-4*1.11)]

theorem right_box {b : ℝ} (h : 0.16019 ≤ b) : Size (Wide.rightSide b inTest) 5.8 := by
  refine ⟨Wide.right_signal _ _,by norm_num,(Wide.right_price h inTest).trans ?_⟩
  have H0 := on_segment (f := inTest) (a := 0.05) (b := 0.10) (c := 0) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [inTest,inner]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  have H1 := on_segment (f := inTest) (a := 0.10) (b := 0.35) (c := 16) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [inTest,inner]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  have H2 := on_segment (f := inTest) (a := 0.35) (b := 0.9) (c := 11) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [inTest,inner]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  have H3 := on_segment (f := inTest) (a := 0.9) (b := 1.11) (c := 0) (k := 4)
    (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx
      simp only [inTest,inner]
      split_ifs <;> first | rfl | linarith [hx.1,hx.2])
  rw [Wide.weighted,← Wide.flux_sub]
  linarith only [H0,H1,H2,H3,br10.up.1,Wide.br3500.up.2,br90.up.2]

theorem left_one {b : ℝ} (h : b ≤ 0.1602) : Size (Wide.left b (fixed 1)) 3 := by
  refine ⟨Wide.left_signal _ _,by norm_num,(Wide.left_price h (fixed 1)).trans ?_⟩
  have E := on_segment (f := fixed 1) (a := 0.05) (b := 1.11) (c := 1) (k := -4)
    (by norm_num) (by norm_num) zero_le_one (fun _ _ ↦ rfl)
  rw [Wide.weighted,← Wide.flux_sub]
  linarith only [E,Wide.br500.down.2,exp_pos (-4*1.11)]

theorem right_one {b : ℝ} (h : 0.16019 ≤ b) : Size (Wide.rightSide b (fixed 1)) 1 := by
  refine ⟨Wide.right_signal _ _,by norm_num,(Wide.right_price h (fixed 1)).trans ?_⟩
  have E := on_segment (f := fixed 1) (a := 0.05) (b := 1.11) (c := 1) (k := 4)
    (by norm_num) (by norm_num) zero_le_one (fun _ _ ↦ rfl)
  rw [Wide.weighted,← Wide.flux_sub]
  linarith only [E,exp_end,exp_pos (4*0.05)]

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.left_box
#check @Smooth.right_box
#check @Smooth.left_one
#check @Smooth.right_one
#print axioms Smooth.left_box
#print axioms Smooth.right_box
#print axioms Smooth.left_one
#print axioms Smooth.right_one
