module

public import Ruler170.Defect

/-!
# Uniform estimates along the arc of solutions

Starting from the large box in the definition of a candidate, four direct
substitutions suffice. All the trial errors below compare known functions.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

variable {a s x : ℝ} {g f v h : ℝ → ℝ}

theorem axis_mem : (0.160103 : ℝ) ∈ axis := by norm_num [axis]

theorem axis_length {u : ℝ} (hs : s ∈ axis) (hu : u ∈ axis) : s-u ≤ 0.0002 := by
  linarith only [(axis_bounds hs).2,(axis_bounds hu).1]

theorem axis_pos (hs : s ∈ axis) : 0 < s := by linarith only [(axis_bounds hs).1]

theorem axis_one (hs : s ∈ axis) : s ≤ 1 := by linarith only [(axis_bounds hs).2]

theorem axis_tail (hs : s ∈ axis) (t : ℝ) (hs' : s ≤ t) (ht : t ≤ 0.160297) :
    t ∈ axis := ⟨(axis_bounds hs).1.trans hs',ht⟩

theorem axis_left (hs : s ∈ axis) (hf : Piece s f) : Piece 0.160103 f :=
  hf.extend (axis_bounds hs).1

theorem Piece.strip (hf : Piece 0.160103 f)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (late : ∀ t, 0.160297 ≤ t → |f t| ≤ A)
    (early : ∀ t ∈ axis, |f t| ≤ B) :
    size f ≤ 0.84*A + 0.0002*B := by
  let S := Icc (0.160103 : ℝ) 1
  let E := axis.indicator fun _ ↦ B
  have ht : MeasurableSet axis := measurableSet_Icc
  have ic : IntegrableOn (fun _ ↦ A) S :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have ie : IntegrableOn E S :=
    (integrableOn_const (μ := volume) (s := S) (C := B) isCompact_Icc.measure_ne_top).indicator ht
  have H : size f ≤ ∫ t in S, A + E t := by
    unfold size
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf.absolute.off]
    refine setIntegral_mono_on hf.integrable.abs.integrableOn (ic.add ie) measurableSet_Icc ?_
    intro t ht'
    by_cases h : 0.160297 ≤ t
    · exact (late _ h).trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ hb) t))
    · have h' : t ∈ axis := ⟨ht'.1,le_of_not_ge h⟩
      unfold E
      rw [indicator_of_mem h']
      exact (early _ h').trans (le_add_of_nonneg_left ha)
  have sub : axis ⊆ S := Icc_subset_Icc_right (by norm_num)
  rw [integral_add ic ie] at H
  have cut : (∫ t in S, E t) = (0.160297-0.160103)*B := by
    unfold E
    rw [setIntegral_indicator ht, inter_eq_self_of_subset_right sub, setIntegral_const,axis,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
  rw [cut, setIntegral_const,Real.volume_real_Icc_of_le (by norm_num),smul_eq_mul] at H
  linarith only [H,ha,hb]

namespace Trial
variable (data : Trial a s g)
include data

theorem smaller (hf : Box s 0.018 x f) (eq : Step a s g x f x f)
    {A B U V : ℝ} (hu : |x| ≤ A) (hv : ∀ t, |f t| ≤ B)
    (ha : 0.000307+7.726*(0.000192+(A*B+0.68*B*B)) ≤ 5.24*U)
    (hb : 7.726*(0.000192+(A*B+0.68*B*B))+5.32*U ≤ V) :
    |x| ≤ U ∧ ∀ t, |f t| ≤ V := by
  let E := 0.000192+(A*B+0.68*B*B)
  have hn : 0 ≤ E := by
    have := (abs_nonneg _).trans hu
    have := (abs_nonneg _).trans (hv 0)
    unfold E
    positivity
  have H (t : ℝ) (ht : t ∈ Icc s 1) : |joint a g x f t| ≤ E := by
    rw [eq.2 t ht]
    unfold rhs
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (data.residual t ht) (quad_bound hf.piece data.loc ht.1 hu hv)
  obtain ⟨ls,lv⟩ := data.bound.control hf.piece hn H
  rw [eq.1,abs_neg] at ls
  unfold E at ls lv
  have hx : |x| ≤ U := by linarith only [ls,ha,data.bd]
  exact ⟨hx,fun t ↦ by linarith only [lv t,hb,hx]⟩

theorem uniform (c : Candidate x s f) :
    |x-a| ≤ 0.00036 ∧ ∀ t, |f t - g t| ≤ 0.0035 := by
  obtain ⟨hf,eq⟩ := data.to_fixed c
  obtain ⟨u,v⟩ := data.smaller hf eq (U := 0.001145) (V := 0.01179) hf.scalar hf.func (by norm_num) (by norm_num)
  obtain ⟨u',v'⟩ := data.smaller hf eq (U := 0.000501) (V := 0.00499) u v (by norm_num) (by norm_num)
  obtain ⟨u'',v''⟩ := data.smaller hf eq (U := 0.000371) (V := 0.00361) u' v' (by norm_num) (by norm_num)
  exact data.smaller hf eq (U := 0.00036) (V := 0.0035) u'' v'' (by norm_num) (by norm_num)

end Trial

/-- Numerical data on the trial functions for the whole interval. -/
structure Family (h : ℝ → ℝ) : Prop where
  central : Central h
  clip : ∀ s ∈ axis, ∃ g, Trial a₀ s g ∧ ∀ t, |g t - h t| ≤ 0.000307
  height : ∀ t, |h t| ≤ 1.6

namespace Family
variable (data : Family h)
include data

theorem full (c : Candidate a s f) :
    |a-a₀| ≤ 0.00036 ∧ ∀ t, |f t - h t| ≤ 0.00381 := by
  obtain ⟨g,tr,hg⟩ := data.clip _ c.start
  obtain ⟨ha,hf⟩ := tr.uniform c
  exact ⟨ha,fun t ↦ by linarith only [abs_sub_le (f t) (g t) (h t),hf t,hg t]⟩

theorem existence (hs : s ∈ axis) : ∃ a f, Candidate a s f ∧
    ∀ x v, Candidate x s v → x = a ∧ v = f := by
  obtain ⟨g,tr,_⟩ := data.clip _ hs
  exact tr.branch

theorem unique (p : Candidate a s f) (q : Candidate x s v) : a = x ∧ f = v := by
  obtain ⟨_,_,_,hu⟩ := data.existence p.start
  obtain ⟨hp,hp'⟩ := hu _ _ p
  obtain ⟨hq,hq'⟩ := hu _ _ q
  exact ⟨hp.trans hq.symm,hp'.trans hq'.symm⟩

end Family
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Family.full
