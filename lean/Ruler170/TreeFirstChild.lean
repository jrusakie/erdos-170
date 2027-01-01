module

public import Ruler170.TreeFirstGrid

/-!
# A comparison on the whole sector from 0 to 1.46

Only the harmonic tone and three other frequencies enter the proof.
The linear row applies to any context containing the band and arc.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees
open Harmonic RootArc Ruler170.Borel

variable {p : Schedule} {Γ : Context}

namespace Rows

theorem empty_rhs : (empty p Γ).rhs = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i

theorem empty_left (f : Test) (x : ℝ) : (empty p Γ).diff₁ f x = f.val x := by
  apply Eq.trans _ (sub_zero (f.val x))
  apply congrArg (fun y : ℝ ↦ f.val x - y)
  exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i

theorem empty_right (g : Test) (x : ℝ) : (empty p Γ).diff₂ g x = g.val x := by
  apply Eq.trans _ (sub_zero (g.val x))
  apply congrArg (fun y : ℝ ↦ g.val x - y)
  exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i

variable (a : Rows p Γ) {t : ℝ} (h : t ∈ p.freqs) (w r ψ : ℝ) (hw : 0 ≤ w)

def polar : Rows p Γ := a.prepend (.disk h (r*cos ψ) (r*sin ψ)) w hw

theorem polar_rhs : (a.polar h w r ψ hw).rhs = w*(-box t-r^2) + a.rhs := by
  rw [polar,prepend_rhs,mul_pow,mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]

theorem polar_left (f : Test) (x : ℝ) :
    (a.polar h w r ψ hw).diff₁ f x = a.diff₁ f x - w*(2*r*cos (t*(x-1/2)-ψ)) := by
  rw [polar,prepend_left,cos_sub]
  change a.diff₁ f x - w*(2*(r*cos ψ*cos (t*(x-1/2)) + r*sin ψ*sin (t*(x-1/2)))) = _
  ring

theorem polar_right (g : Test) (x : ℝ) :
    (a.polar h w r ψ hw).diff₂ g x = a.diff₂ g x - w*cos (t*x) := by
  rw [polar,prepend_right]
  rfl

end Rows

namespace First

def Tones (p : Schedule) : Prop :=
  tone ∈ p.freqs ∧ 11 ∈ p.freqs ∧ 17 ∈ p.freqs ∧ 4.3 ∈ p.freqs

def firstArc : Arc := ⟨0.73,0.73⟩

theorem first_iff {x : ℝ} : firstArc.Contains x ↔ 0 ≤ x ∧ x ≤ 1.46 := by
  rw [Arc.iff,mem_Icc]
  norm_num [Arc.lo,Arc.hi,firstArc]

variable (u : Tones p)
  (d : Direction p Γ tone 0.2916 0.3136 0.73 0.73)

def group : Rows p Γ :=
  let m := (Rows.empty p Γ).prepend .mass 0.141 (by norm_num)
  let c := m.prepend (.chord d) 2.071 (by norm_num)
  let a := c.polar u.2.1 1.768 (-0.504) 0.813 (by norm_num)
  let b := a.polar u.2.2.1 0.061 0.57 1.381 (by norm_num)
  b.polar u.2.2.2 3.857 (-0.103) 0.256 (by norm_num)

theorem group_price : (group u d).rhs = price := by
  unfold group
  simp only [Rows.polar_rhs,Rows.prepend_rhs,Rows.empty_rhs,price]
  ring

theorem group_primary (x : ℝ) :
    (group u d).diff₁ (left 0.1) x = (left 0.1).val x + primary x := by
  unfold group
  simp only [Rows.polar_left,Rows.prepend_left,Rows.empty_left]
  change (left 0.1).val x - 0.141*((1.56027794204+1.5610178219)*1) -
    2.071*(cos 0.73*cos (tone*(x-1/2))+sin 0.73*sin (tone*(x-1/2))) - _ - _ - _ = _
  rw [primary,cos_sub (tone*(x-1/2)) 0.73]
  ring

theorem group_secondary (x : ℝ) : (group u d).diff₂ 0 x = secondary x := by
  unfold group
  simp only [Rows.polar_right,Rows.prepend_right,Rows.empty_right,scale_eq]
  change 0 - 0.141*(-1) - 2.071*(-(10/11)*cos 0.73*cos (tone*x)) - _ - _ - _ = _
  unfold secondary
  ring

include u d in
theorem linear : Linear p Γ (left 0.1) 0 0.5 := by
  refine Linear.of_bounds (group u d) (l := -0.011) (r := -4.15)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [group_price]
    exact paid
  · intro x hx
    rw [group_primary]
    exact primary_bound x hx
  intro x hx
  rw [group_secondary]
  exact secondary_bound x hx

include u in
theorem sector (e : firstArc.atom tone ∈ Γ) : Derives p Γ [[leftHalf]] := by
  refine .add (a := Fact.band tone 0.2916 0.3136) (.initial u.1 tone_pos band_low band_high) ?_
  refine .add (a := leftHalf) (.linear (linear u
    ⟨u.1,by norm_num,by norm_num,List.mem_cons_self,List.mem_cons_of_mem _ e,
      by linarith only [pi_gt_d6]⟩)) ?_
  exact .finish List.mem_cons_self (by simp)

include u in
theorem child : Derives p [(cuts 0).atom tone] [[leftHalf]] := by
  refine .add (.shift (cuts 0) firstArc List.mem_cons_self ?_) (sector u List.mem_cons_self)
  intro x h
  change (segment 1.241 1.46).Contains x at h
  obtain ⟨a,b⟩ := inside.mp h
  exact Arc.fits (first_iff.mpr ⟨by linarith,b⟩)

end First
end Ruler170.Branches.Trees

open Ruler170.Branches.Trees.First
#check @linear
#check @sector
#check @child
#print axioms group_price
#print axioms linear
#print axioms sector
#print axioms child
