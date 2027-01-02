module

public import Ruler170.SpillAfter

/-! El segundo miembro de la prueba de exceso para t entre tres décimas y uno. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

theorem exp_middle : exp 1.2 ≤ 3.4 := by
  have E := exp_bound_div_one_sub_of_interval (x := 0.2) (by norm_num) (by norm_num)
  rw [show (1.2:ℝ) = 1+0.2 by norm_num,Real.exp_add]
  exact (mul_le_mul Enclose.exp_unit E (exp_pos _).le (by norm_num)).trans (by norm_num)

variable {A : Axes} {Z : Test} {u : Front} (d : Domain (exactSource A Z) u)

include d

theorem W_top {x : ℝ} (e : x ∈ Icc (-0.11:ℝ) 1.11) : u.W.val x ≤ 1.6 := by
  rcases le_total x 1 with q|q
  · exact (w_bound d (abs_le.mpr ⟨le_trans (by norm_num) e.1,q⟩)).trans (by norm_num)
  obtain ⟨w,S⟩ := d.stationary
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first]
  exact S.extension_cap ⟨q,e.2.trans (by norm_num)⟩

theorem loss_top (k : Tilt) (x : ℝ) : (u.loss k).val x ≤ 3.8 := by
  have b := (begin_bound d).1
  have c : (u.low k).val x ≤ 1.3*(0.055*32*1.633) := by
    apply tilted_upper (by norm_num)
    intro z _
    change mask u.b (x-z) * u.shape.val (x-z) ≤ _
    have U : mask u.b (x-z) ≤ 0.055*32 := by
      unfold mask
      by_cases a : x-z ∈ Icc u.b 1
      · rw [indicator_of_mem a,Borel.weight]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (exp_le_exp.mpr (by linarith only [a.2,b])).trans Enclose.exp_end
      rw [indicator_of_notMem a]
      norm_num
    exact (mul_le_mul_of_nonneg_left (shape_cap d _) (mask_pos _ _)).trans
      (mul_le_mul_of_nonneg_right U (by norm_num))
  have p := mul_le_mul (beta_cap d) (Z_abs d k x) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at p
  rw [Front.loss,sub_val,scale_val]
  linarith only [(abs_le.mp p).1,c]

theorem mixed_upper (k : Tilt) {t M : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1)
    (stages : (t ≤ 0.35 ∧ M = 1.8) ∨ M = 5.4) :
    ceiling (u.loss k) (Ioo (t-u.b) t) + ceiling (u.U k) (Ioo (t-u.b) t) ≤ M := by
  obtain ⟨b,e⟩ := begin_bound d
  rcases stages with ⟨h,rfl⟩ | rfl
  · rw [show (1.8:ℝ) = 0.45+1.35 by norm_num]
    apply add_le_add (least (by norm_num) ?_) (least (by norm_num) ?_)
    · intro x hx
      have E := loss_cap d k (t := x) (by linarith only [hx.2,h])
        ((exp_le_exp.mpr (by linarith only [hx.2,h,b])).trans exp_middle)
      linarith only [E]
    intro x hx
    exact U_cap d k (by linarith only [ht.1,hx.1,e]) (by linarith only [hx.2,h])
  rw [show (5.4:ℝ) = 3.8+1.6 by norm_num]
  apply add_le_add (least (by norm_num) (fun x _ ↦ loss_top d k x)) (least (by norm_num) ?_)
  intro x hx
  apply average_upper
  intro z hz
  exact W_top d ⟨by linarith only [hz.2,ht.1,hx.1,e],by linarith only [hz.1,hx.2,ht.2]⟩

theorem joint_lower (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1) :
    0.310961 ≤ (u.a+u.β)*(u.U k).val t := by
  have L : 0.621922 ≤ u.a+u.β := by linarith only [d.shift,d.gap.1,d.A.1]
  exact le_trans (by norm_num : (0.310961:ℝ) ≤ 0.621922*0.5)
    (mul_le_mul L (U_floor d k ht) (by norm_num) (by linarith only [L]))

theorem after_floor (k : Tilt) {t z : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1) (hz : |(u.Z k).val t| ≤ z) :
    0.310961 - 0.627*0.006212*z - 0.00091 ≤ u.after k t := by
  obtain ⟨w,S⟩ := d.stationary
  have ha : |u.a| ≤ 0.627 := by
    rw [abs_of_pos S.1.atom_pos]
    linarith only [(Enclose.verified_residuals.narrow.toTables.narrow S).2.1]
  have e := mul_le_mul (mul_le_mul ha (beta_cap d) (abs_nonneg _) (by norm_num)) hz
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← abs_mul] at e
  rw [after_eq (extended d) k (by linarith only [ht.1,(begin_bound d).2]) ht.2]
  linarith only [joint_lower d k ht,(abs_le.mp e).2,(abs_le.mp (quadratic_loss d k t)).1]

theorem no_cut (k : Tilt) {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 1) :
    0.245 ≤ floorAt u k t 0.00538 0 ∧ (t ≤ 0.35 → 0.269 ≤ floorAt u k t 0.00538 0) := by
  have a : mean k.K 0 = 0 := (Borel.slice (lift k.K)).map_zero
  rw [floorAt,a,show read 0 u.ref = 0 from u.ref.val.map_zero]
  constructor
  · have v := mul_le_mul_of_nonneg_left (mixed_upper d k (M := 5.4) ht (Or.inr rfl)) d.gap.1
    linarith only [v,d.gap.2,after_floor d k ht (Z_abs d k _)]
  intro h
  have v := mul_le_mul_of_nonneg_left (mixed_upper d k (M := 1.8) ht (Or.inl ⟨h,rfl⟩)) d.gap.1
  linarith only [v,d.gap.2,after_floor d k ht (Z_cap d k (h.trans (by norm_num)))]

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @loss_top
#check @mixed_upper
#check @after_floor
#check @no_cut
#print axioms loss_top
#print axioms mixed_upper
#print axioms after_floor
#print axioms no_cut
