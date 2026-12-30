module

public import Ruler170.Curvature

/-!
# The boundary terms in the mass identity

Both terms are nonnegative. They vanish outside the interval joining the
two free boundaries, whence their integrals are quadratic in the change of
the atom. These upper bounds will also give continuity of the defect.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

def slackP (a : ℝ) (f g w : ℝ → ℝ) (t : ℝ) :=
  (g t-f t)*(1 - adj a f w t)
def slackD (b : ℝ) (g w : ℝ → ℝ) (t : ℝ) :=
  w t * (b*g t+phi g t-1)

variable {a b s r : ℝ} {w h p v f g : ℝ → ℝ}

private theorem short_integral {F : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (test : ∀ t, F t = 0 ∨ (t ∈ Icc s r ∧ 0 ≤ F t ∧ F t ≤ M)) :
    0 ≤ (∫ t, F t) ∧ (∫ t, F t) ≤ M * |r-s| := by
  constructor
  · refine integral_nonneg fun t ↦ ?_
    exact (test t).elim (fun e ↦ e.ge) (fun u ↦ u.2.1)
  have off : ∀ t, t ∉ Icc s r → F t = 0 :=
    fun t ht ↦ (test t).resolve_right (fun k ↦ ht k.1)
  have bound (t : ℝ) (_ : t ∈ Icc s r) : ‖F t‖ ≤ M := by
    rcases test t with e|⟨_,u,k⟩
    · simpa only [e,norm_zero]
    · rw [Real.norm_eq_abs,abs_of_nonneg u]; exact k
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top bound).trans ?_
  rw [Real.volume_real_Icc]
  exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) hm

theorem Adjoint.before (d : Adjoint a s f w) {t : ℝ} (ht : t < s)
    (A : Candidate a s f) : adj a f w t = corr w f t := by
  rw [adj,d.off t (fun h ↦ ht.not_ge h.1),mul_zero,zero_add]
  unfold symm corr
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp
  by_cases hx : x ∈ Icc s 1
  · rw [A.off (t-x) (fun e ↦ by linarith [hx.1,e.1,A.start_pos]),zero_add,add_comm t]
  · rw [d.off x hx,zero_mul,zero_mul]

namespace Arc
variable (data : Arc h v p)
include data

theorem primal (A : Candidate a s f) (B : Candidate b r g) (d : Adjoint a s f w) :
    0 ≤ (∫ t, slackP a f g w t) ∧ (∫ t, slackP a f g w t) ≤ 40.5*(b-a)^2 := by
  obtain ⟨len,_,diff,_⟩ := data.slope.both A B
  have pos := (data.dual.comparison A d).1
  have H (t : ℝ) : slackP a f g w t = 0 ∨
      (t ∈ Icc r s ∧ 0 ≤ slackP a f g w t ∧ slackP a f g w t ≤ 13.5 * |b-a|) := by
    by_cases ht : t ∈ Icc s 1
    · left
      rw [slackP,show adj a f w t = 1 from d.eqn _ ht,sub_self,mul_zero]
    by_cases hu : t ∈ Icc r 1
    · have hts : t < s := lt_of_not_ge fun e ↦ ht ⟨e,hu.2⟩
      have ax := axis_tail B.start t hu.1 (hts.le.trans (axis_bounds A.start).2)
      have lo : 0 ≤ corr w f t := by
        refine integral_nonneg fun x ↦ mul_nonneg ?_ (A.nonneg _)
        by_cases hx : x ∈ Icc s 1
        · exact (pos x hx).le
        · rw [d.off x hx]
      have hi := data.dual.edge_le A d ax
      have D := diff t
      rw [A.off _ ht,sub_zero,abs_of_nonneg (B.nonneg _)] at D
      right
      rw [slackP,A.off t ht,sub_zero,d.before hts A]
      exact ⟨⟨hu.1,hts.le⟩,mul_nonneg (B.nonneg _) (sub_nonneg.mpr hi),
        (mul_le_of_le_one_right (B.nonneg t) (sub_le_self _ lo)).trans D⟩
    · left
      rw [slackP,A.off t ht,B.off t hu,sub_self,zero_mul]
  have C := short_integral (by positivity) H
  rw [abs_sub_comm s r] at C
  have L := mul_le_mul_of_nonneg_left len (abs_nonneg (b-a))
  have Z : |b-a| * |b-a| = (b-a)^2 := by rw [← sq,sq_abs]
  exact ⟨C.1,by linarith only [C.2,L,Z]⟩

theorem changed (A : Candidate a s f) (B : Candidate b r g) {t : ℝ} (ht : t ∈ Icc s 1) :
    |b*g t + phi g t - 1| ≤ 51 * |b-a| := by
  have diff := (data.slope.both A B).2.2.1
  have hg := axis_left B.start B.piece
  have hf := axis_left A.start A.piece
  have F : size f ≤ 1.47 := (A.piece.size_le A.start (by norm_num) A.height).trans (by norm_num)
  have G : size g ≤ 1.47 := (B.piece.size_le B.start (by norm_num) B.height).trans (by norm_num)
  have c₁ := ((hg.sub hf).corr_left hg diff t).trans
    (mul_le_mul_of_nonneg_right G (by positivity))
  have c₂ := ((hg.sub hf).corr_size diff hf.integrable t).trans
    (mul_le_mul_of_nonneg_right F (by positivity))
  have eq : b*g t + phi g t - 1 =
      ((b-a)*g t+a*(g t-f t)) + (corr (g-f) g t + corr f (g-f) t) := by
    rw [hg.corr_sub_left hf hg,hf.corr_sub_right hg hf]
    have H : a*f t+corr f f t = 1 := A.eqn t ht
    change b*g t + corr g g t - 1 = _
    linarith only [H]
  have h₁ : |(b-a)*g t| ≤ |b-a| * 1.75 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (B.height t) (abs_nonneg _)
  have h₂ : |a*(g t-f t)| ≤ 0.65*(13.5 * |b-a|) := by
    rw [abs_mul,abs_of_pos A.atom_pos]
    exact mul_le_mul (by linarith only [(abs_le.mp A.atom).2]) (diff t)
      (abs_nonneg _) (by norm_num)
  rw [eq]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    ((abs_add_le _ _).trans (add_le_add c₁ c₂))).trans ?_)
  linarith only [abs_nonneg (b-a)]

theorem dual_slack (A : Candidate a s f) (B : Candidate b r g) (d : Adjoint a s f w) :
    0 ≤ (∫ t, slackD b g w t) ∧ (∫ t, slackD b g w t) ≤ 207*(b-a)^2 := by
  have len := (data.slope.both A B).1
  obtain ⟨pos,bd,_⟩ := data.dual.comparison A d
  have H (t : ℝ) : slackD b g w t = 0 ∨
      (t ∈ Icc s r ∧ 0 ≤ slackD b g w t ∧ slackD b g w t ≤ 69 * |b-a|) := by
    by_cases ht : t ∈ Icc s 1
    · by_cases hr : r ≤ t
      · left
        rw [slackD,B.eqn t ⟨hr,ht.2⟩,sub_self,mul_zero]
      have tr := (lt_of_not_ge hr).le
      right
      refine ⟨⟨ht.1,tr⟩,?_,?_⟩
      · unfold slackD
        rw [B.off t (fun e ↦ hr e.1),mul_zero,zero_add]
        exact mul_nonneg (pos _ ht).le (sub_nonneg.mpr
          (B.profile.phi_lower (Profile.window B.atom (axis_bounds B.start).1)
            (A.start_pos.le.trans ht.1) tr))
      · refine (le_abs_self _).trans ?_
        rw [slackD,abs_mul]
        apply (mul_le_mul (bd t) (data.changed A B ht) (abs_nonneg _) (by norm_num)).trans
        linarith only [abs_nonneg (b-a)]
    · left
      rw [slackD,d.off t ht,zero_mul]
  have C := short_integral (by positivity) H
  have L := mul_le_mul_of_nonneg_left len (abs_nonneg (b-a))
  have Z : |b-a| * |b-a| = (b-a)^2 := by rw [← sq,sq_abs]
  exact ⟨C.1,by linarith only [C.2,L,Z]⟩

end Arc
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Arc.primal
#print axioms Ruler170.Stationary.Arc.dual_slack
