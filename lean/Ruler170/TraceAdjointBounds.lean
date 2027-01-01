module

public import Ruler170.TraceExtension
public import Ruler170.JetResult

/-!
# Sharp primal comparison and two local adjoint tests

The clipping cost is proportional to the actual displacement of the
endpoint. The two boxes proposed in notice 3-3 refer to the central
profile, before transporting them to the selected solution.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Enclose
open Ruler170.Exact.Short Ruler170.Stationary

theorem dual_end_check : dual.check B B ⟨780000,1300000⟩ 0 = true := by decide +kernel

theorem dual_strip_check :
    dual.check (7297*10^41) (84*10^43) ⟨1170000,1300000⟩ 1 = true := by decide +kernel

theorem dual_end : 0.78 ≤ dual.val 1 := by
  have E := (from_box (Data.cert dual_ok dual_end_check 1 ⟨by norm_num [b₀],le_rfl⟩
    (by rw [edge_end]; exact ⟨le_rfl,le_rfl⟩))).1
  norm_num at E
  linarith only [E]

theorem dual_strip (t : ℝ) (ht : t ∈ Icc 0.7297 0.84) : 1.17 ≤ dual.val t := by
  have x : t ∈ Icc b₀ 1 := ⟨le_trans (by norm_num [b₀]) ht.1,ht.2.trans (by norm_num)⟩
  have l : edge (7297*10^41) = 0.7297 := by norm_num [edge,B]
  have r : edge (84*10^43) = 0.84 := by norm_num [edge,B]
  have E := (from_box (Data.cert dual_ok dual_strip_check t x (by rwa [l,r]))).1
  norm_num at E
  linarith only [E]

end Ruler170.Enclose

namespace Ruler170.Stationary
open Ruler170.Enclose

variable {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w)

include S in
theorem Solution.primal_close (t : ℝ) : |h t - Exact.Short.seed.val t| ≤ 1.1e-38 := by
  have T := verified_residuals.narrow.toTables
  obtain ⟨u,F,C,_⟩ := T.family.existence centre_mem
  obtain ⟨ha,hf,_⟩ := T.central.error C
  have l := T.arc.locate S
  have e : |a-a₀| ≤ 8e-40 := (abs_of_pos l.1).le.trans l.2.1.le
  have d := (T.responses.both C S.1).2.2.1 t
  have p := abs_sub_le a a₀ u
  rw [abs_sub_comm a₀ u] at p
  linarith only [abs_sub_le (h t) (F t) (Exact.Short.seed.val t),d,p,ha,hf t,e]

include S in
theorem Solution.pad_cost {v : ℝ → ℝ} (V : Piece b₀ v)
    {K : ℝ} (bound : ∀ t, |v t| ≤ K) :
    size (padded b v (v b₀)-v) ≤ 2.36e-39*K := by
  have L := (verified_residuals.narrow.toTables.arc.locate S).2.2
  have le := (sub_pos.mp L.1).le
  have off (x : ℝ) (hx : x ∉ Icc b b₀) :
      |(padded b v (v b₀)-v) x| = 0 := by
    rw [Pad.strip V _ (by rwa [min_eq_left le,max_eq_right le]),abs_zero]
  have bd (x : ℝ) (_ : x ∈ Icc b b₀) : ‖|(padded b v (v b₀)-v) x|‖ ≤ K := by
    rw [Real.norm_eq_abs,abs_abs]
    exact Pad.diff V S.1.start (bound _) (fun t _ ↦ bound t) x
  unfold size
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top bd).trans
  rw [Real.volume_real_Icc_of_le le,mul_comm]
  exact mul_le_mul_of_nonneg_right L.2.1.le ((abs_nonneg _).trans (bound 0))

include S in
theorem Solution.h_top (t : ℝ) : h t ≤ 1.6 := by
  apply (S.1.profile.bound t).trans
  rw [div_le_iff₀ S.1.atom_pos]
  linarith only [(verified_residuals.narrow.toTables.narrow S).1]

include S in
theorem Solution.h_after {t : ℝ} (l : 0.32 ≤ t) (u : t ≤ 1) : 0.5 ≤ h t := by
  have e := (abs_le.mp (S.1.close 0.32 (by norm_num))).1
  norm_num [model,quintic] at e
  apply le_trans _ (S.1.monotone (show (0.32:ℝ) ∈ Iic 1 by norm_num) u l)
  linarith only [e]

include S in
theorem Solution.w_box (t : ℝ) : 0 ≤ w t ∧ w t ≤ 1.35 := by
  obtain ⟨p,hv,_⟩ := verified_residuals.narrow.toTables.multipliers.comparison S.1 S.2.1
  refine ⟨?_,(abs_le.mp (hv t)).2⟩
  by_cases e : t ∈ Icc b 1
  · exact (p t e).le
  rw [S.2.1.off t e]

end Ruler170.Stationary
open Ruler170.Enclose Ruler170.Stationary.Solution
#check @primal_close
#print axioms dual_strip
#print axioms dual_end
#print axioms primal_close
#print axioms pad_cost
#print axioms h_top
#print axioms h_after
#print axioms w_box
