module

public import Ruler170.RationalInverse

/-!
# Norm and equations of the finite bordered solve
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Series

variable {h v p : ℝ → ℝ} {s : ℝ} (T : Narrow h v p)
include T

theorem Narrow.clip (hs : |s-b₀| ≤ Rate.halfWidth 0) : ∀ t,
    |padded s h 0 t - h t| ≤ 0.000004 := by
  intro t
  by_cases ht : t ∈ Icc s 1
  · rw [Pad.zero_on T.primal ht,sub_self,abs_zero]
    norm_num
  rw [(Pad.piece T.primal s 0).off t ht,zero_sub,abs_neg]
  by_cases hu : t ∈ Icc b₀ 1
  · have u := le_of_not_ge (fun h ↦ ht ⟨h,hu.2⟩)
    have hw := (abs_le.mp hs).2
    norm_num [Rate.halfWidth] at hw
    exact T.tip _ ⟨hu.1,by linarith⟩
  rw [T.primal.off _ hu,abs_zero]
  norm_num

theorem Narrow.close (hs : |s-b₀| ≤ Rate.halfWidth 0) :
    Nearby s (linear a₀ (padded s h 0))
      ((Mesh.grid (narrow hs)).model a₀ (Mesh.mat .primal h)) 0.013 := by
  have E : Mesh.Oscillation .primal h 0.000001 6.12 := by
    obtain ⟨e,b,a⟩ := T.mesh.all .primal
    refine ⟨e,b,fun i j t y ht hy ↦ a i j t y ?_ ?_⟩
    · linarith only [ht]
    · linarith only [hy]
  have hw : |s-b₀| ≤ 0.000001 := by simpa [Rate.halfWidth] using hs
  exact Mesh.nearby E (by norm_num) T.mesh.height (narrow hs) hw (Pad.piece T.primal s 0)
    (show |a₀-a₀| ≤ (0:ℝ) by simp) (T.clip hs) (by norm_num)

theorem Narrow.direction_solve (hs : |s-b₀| ≤ Rate.halfWidth 0) :
    let A := Mesh.grid (narrow hs)
    let M := Mesh.mat .primal h
    let g := padded s h 0
    let u := A.invert a₀ M (fun t ↦ -g t)
    Piece s u ∧ (∀ t ∈ Icc s 1, A.model a₀ M u t = -g t) ∧
    4.8 ≤ u s ∧ ∀ t, |u t| ≤ 5.75 := by
  let A := Mesh.grid (narrow hs)
  let M := Mesh.mat .primal h
  let g := padded s h 0
  let u := A.invert a₀ M (fun t ↦ -g t)
  have hg := Pad.piece T.primal s 0
  have test (t : ℝ) (_ : t ∈ Icc s 1) : |-g t| ≤ 1.6 := by
    rw [abs_neg]
    exact Pad.height T.mesh.height (by norm_num) _
  obtain ⟨pu,eu,_⟩ := A.invert_spec (F := fun t ↦ -g t) T.mesh.primal hg.meas.neg (by norm_num) test
  obtain ⟨q,r,hq,hr,hf,lo,hi⟩ := T.toTables.direction_test (narrow hs)
  have bd (t : ℝ) : |q t| ≤ 5.32 - 7.726*r := by linarith only [hi t]
  have z : 0 ≤ 5.32 - 7.726*r := (abs_nonneg _).trans (bd 0)
  have residual (t : ℝ) (ht : t ∈ Icc s 1) :
      |A.model a₀ M (u-q) t| ≤ r + 0.013*(5.32-7.726*r) := by
    rw [(A.regular M).sub _ _ pu hq t ht,eu _ ht]
    have e := T.close hs _ hq _ z bd _ ht
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp e).1,(abs_le.mp (hf _ ht)).2]
    · linarith only [(abs_le.mp e).2,(abs_le.mp (hf _ ht)).1]
  have H := (A.resolvent T.mesh.primal).norm _ (pu.sub hq) _ (by positivity) residual
  simp only [Pi.sub_apply] at H
  refine ⟨pu,eu,?_,fun t ↦ ?_⟩
  · linarith only [(abs_le.mp (H s)).1,lo,hr]
  · have E := abs_sub_le (u t) (q t) 0
    rw [sub_zero,sub_zero] at E
    linarith only [E,H t,hi t,hr]

theorem Narrow.solve_spec (hs : |s-b₀| ≤ Rate.halfWidth 0)
    {Y : Pair} {r : ℝ} (data : Input s Y r) :
    let X := solve (narrow hs) h Y
    InBox s X (15*r) ∧ X.2 s = Y.1 ∧ ∀ t ∈ Icc s 1, D (narrow hs) h X t = Y.2 t := by
  let A := Mesh.grid (narrow hs)
  let M := Mesh.mat .primal h
  let g := padded s h 0
  let u := A.invert a₀ M Y.2
  let q := A.invert a₀ M (fun t ↦ -g t)
  let x := (Y.1 - u s)/q s
  have r0 := (abs_nonneg _).trans data.val
  obtain ⟨hu,eu,bu⟩ := A.invert_spec T.mesh.primal data.meas r0 data.bound
  obtain ⟨hq,eq,lq,bq⟩ := T.direction_solve hs
  have qp : 0 < q s := by linarith only [lq]
  have xx : |x| ≤ 1.5*r := by
    rw [show x = _ from rfl,abs_div,abs_of_pos qp,div_le_iff₀ qp]
    have u1 : |u s| ≤ 6.02*r := bu _
    linarith only [data.val,u1,abs_sub Y.1 (u s),mul_le_mul_of_nonneg_left lq r0,r0]
  have bound (t : ℝ) : |(u+x • q) t| ≤ 15*r := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have w : |x*q t| ≤ 1.5*r*5.75 := by
      rw [abs_mul]
      exact mul_le_mul xx (bq _) (abs_nonneg _) (by positivity)
    linarith only [abs_add_le (u t) (x*q t),w,bu t,r0]
  refine ⟨⟨hu.add (hq.smul x),show |x| ≤ 15*r by linarith only [xx,r0],bound⟩,?_,?_⟩
  · change (u+x • q) s = _
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show x = _ from rfl,div_mul_cancel₀ _ qp.ne']
    ring
  · intro t ht
    change A.model a₀ M (u+x • q) t + x*g t = _
    rw [A.plus hu hq x t ht,eu t ht,eq t ht]
    ring

end Ruler170.Stationary.Series
#print axioms Ruler170.Stationary.Series.Narrow.solve_spec
