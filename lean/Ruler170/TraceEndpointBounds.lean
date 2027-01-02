module

public import Ruler170.TraceResidualPower

/-!
# Four ranges for the two pointwise tests

The first estimate uses the growth of the adjoint, rather than a bound
uniform over the entire interval. The two tabulated lower bounds have
overlapping closed ranges. The last two estimates also use monotonicity
of the primal density.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Enclose
open Ruler170.Exact.Short Ruler170.Stationary

theorem dual_middle_check :
    dual.check (27*10^43) (41*10^43) ⟨390000,1300000⟩ 3 = true := by decide +kernel

theorem dual_late_check :
    dual.check (41*10^43) B ⟨660000,1300000⟩ 3 = true := by decide +kernel

theorem dual_middle (t : ℝ) (ht : t ∈ Icc 0.27 0.41) : 0.39 ≤ dual.val t := by
  have x : t ∈ Icc b₀ 1 := ⟨le_trans (by norm_num [b₀]) ht.1,ht.2.trans (by norm_num)⟩
  have l : edge (27*10^43) = 0.27 := by norm_num [edge,B]
  have r : edge (41*10^43) = 0.41 := by norm_num [edge,B]
  have E := (from_box (Data.cert dual_ok dual_middle_check t x (by rwa [l,r]))).1
  norm_num at E
  linarith only [E]

theorem dual_late (t : ℝ) (ht : t ∈ Icc 0.41 1) : 0.66 ≤ dual.val t := by
  have x : t ∈ Icc b₀ 1 := ⟨le_trans (by norm_num [b₀]) ht.1,ht.2⟩
  have l : edge (41*10^43) = 0.41 := by norm_num [edge,B]
  have E := (from_box (Data.cert dual_ok dual_late_check t x (by rwa [l,edge_end]))).1
  norm_num at E
  linarith only [E]

theorem exp_early {d : ℝ} (l : 0 ≤ d) (u : d ≤ 0.11) : exp (4*d) ≤ 1 + 5.1*d := by
  have H := Real.exp_bound' (x := 4*d) (by linarith only [l])
    (by linarith only [u]) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  have A := mul_le_mul_of_nonneg_right u l
  have C := mul_le_mul_of_nonneg_right u (sq_nonneg d)
  linarith only [H,A,C,l]

theorem exp_unit : exp 1 ≤ 2.72 := by
  have H := Real.exp_bound' (x := 1) (by norm_num) le_rfl (n := 7) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at H
  linarith only [H]

theorem exp_end : exp 3.36 ≤ 32 := by
  have H := pow_le_pow_left₀ (exp_pos _).le exp_unit 3
  have D := Real.exp_bound_div_one_sub_of_interval (x := 0.36) (by norm_num) (by norm_num)
  rw [show (3.36:ℝ) = (3:ℕ)*1 + 0.36 by norm_num,Real.exp_add,Real.exp_nat_mul]
  exact (mul_le_mul H D (exp_pos _).le (by norm_num)).trans (by norm_num)

end Ruler170.Enclose

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose

variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)
include S

theorem extension_early {t : ℝ} (e : t ∈ Icc b 0.27) :
    0.159 + 0.59*(t-b) ≤ S.extension.val t := by
  have N := verified_residuals.narrow.toTables.narrow S
  have v := S.extension_inner (x := b) ⟨le_rfl,axis_one S.1.start⟩
  rw [S.extension_on S.1.start_pos.le (axis_one S.1.start)] at v
  rw [S.extension_on (S.1.start_pos.le.trans e.1) (e.2.trans (by norm_num))]
  have P := S.w_rise le_rfl e.1 (by linarith only [N.2.2.1,e.2])
  have J := mul_le_mul_of_nonneg_right N.2.1 (sub_nonneg.mpr e.1)
  have D : 0.59*(t-b) ≤ w t - w b := by
    apply le_of_mul_le_mul_left _ S.1.atom_pos
    linarith only [P,J,e.1]
  linarith only [v,D]

theorem extension_middle {t : ℝ} (e : t ∈ Icc 0.27 0.41) : 0.389 ≤ S.extension.val t := by
  have u := e.2.trans (show (0.41:ℝ) ≤ 1 by norm_num)
  rw [S.extension_on (le_trans (by norm_num) e.1) u]
  have E := S.w_close t ⟨le_trans ((axis_bounds S.1.start).2.trans (by norm_num)) e.1,u⟩
  rw [max_eq_right (le_trans (by norm_num [b₀]) e.1)] at E
  linarith only [dual_middle t e,(abs_le.mp E).1]

theorem extension_late {t : ℝ} (e : t ∈ Icc 0.41 1) : 0.65 ≤ S.extension.val t := by
  rw [S.extension_on (le_trans (by norm_num) e.1) e.2]
  have E := S.w_close t ⟨le_trans ((axis_bounds S.1.start).2.trans (by norm_num)) e.1,e.2⟩
  rw [max_eq_right (le_trans (by norm_num [b₀]) e.1)] at E
  linarith only [dual_late t e,(abs_le.mp E).1]

theorem h_late {t : ℝ} (e : t ∈ Icc 0.41 1) : 0.8 ≤ h t := by
  have z := (abs_le.mp (S.1.close 0.41 (by norm_num))).1
  norm_num [model,quintic] at z
  apply le_trans _ (S.1.monotone (show (0.41:ℝ) ∈ Iic 1 by norm_num) e.2 e.1)
  linarith only [z]

theorem h_end {t : ℝ} (e : t ∈ Icc 0.66 1) : 1.44 ≤ h t := by
  have z := (abs_le.mp (S.1.close 0.66 (by norm_num))).1
  norm_num [model,quintic] at z
  apply le_trans _ (S.1.monotone (show (0.66:ℝ) ∈ Iic 1 by norm_num) e.2 e.1)
  linarith only [z]

end Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Stationary.Solution
#print axioms dual_middle_check
#print axioms dual_late_check
#print axioms exp_early
#print axioms exp_end
#print axioms extension_early
#print axioms extension_middle
#print axioms extension_late
#print axioms h_late
#print axioms h_end
