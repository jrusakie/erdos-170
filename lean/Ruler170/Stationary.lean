module

public import Ruler170.MassFormula
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Selection by the third integral equation

The scalar `number` is specified without mentioning a ruler, a feasible
mass, a minimizing operation or a limit. Its existence and uniqueness in
the printed window are deduced from `Arc`, a collection of tests on trial
functions and on linear operators. No hypothesis asserts that a solution
of the nonlinear equations exists.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

/-- Description by the three equations. Use `Arc.number_spec` for the
existence and uniqueness needed to interpret this definite description. -/
def number : ℝ := Classical.epsilon Value

variable {a b s r : ℝ} {w h p v f g q : ℝ → ℝ}

theorem Adjoint.cont (A : Candidate a s f) (d : Adjoint a s f w) :
    ContinuousOn w (Icc s 1) := by
  let k := fun t ↦ f (-t)
  have ik : Integrable k := A.integrable.comp_neg
  have E (x) : symm w f x = corr w k (-x) + corr w f x := by
    unfold corr symm
    rw [← integral_add (d.piece.product ik _) (d.piece.product A.integrable _)]
    congr 1
    funext y
    simp only [k,mul_add,neg_add_rev,neg_neg,sub_eq_add_neg,add_comm]
  have C : Continuous (symm w f) := by
    rw [funext E]
    exact ((d.piece.continuous_corr ik).comp continuous_neg).add
      (d.piece.continuous_corr A.integrable)
  have H : Continuous (fun t ↦ (1-symm w f t)/a) := (continuous_const.sub C).div_const _
  refine H.continuousOn.congr fun t ht ↦ ?_
  change w t = (1-symm w f t)/a
  rw [eq_div_iff A.atom_pos.ne']
  have T : a*w t + symm w f t = 1 := d.eqn _ ht
  linarith only [T]

namespace Arc
variable (data : Arc h v p)
include data

theorem central_sign (A : Candidate a b₀ f) (d : Adjoint a b₀ f w) :
    -7.06e-40 ≤ defect f w ∧ defect f w ≤ -6.99e-40 :=
  data.dual.base.central.defect_bound data.slope.trial A d (data.dual.comparison A d).2.1

theorem secant (A : Candidate a s f) (B : Candidate b r g)
    (d : Adjoint a s f w) (e : Adjoint b r g q) (ls : s ≤ r) :
    0.3*(r-s) ≤ defect f w - defect g q ∧ defect f w - defect g q ≤ 520*(r-s) := by
  obtain ⟨hl,hu⟩ := data.change_defect A B d e ls
  obtain ⟨l,u,_⟩ := data.slope.ordered A B ls
  exact ⟨by linarith only [l,hl],by linarith only [u,hu]⟩

theorem solve : ∃ a s f w, Solution a s f w := by
  have all (s : ℝ) : ∃ a f w, s ∈ axis → Candidate a s f ∧ Adjoint a s f w := by
    by_cases hs : s ∈ axis
    · obtain ⟨a,f,A,_⟩ := data.dual.base.existence hs
      obtain ⟨w,d⟩ := (data.dual.exists_unique A).exists
      exact ⟨a,f,w,fun _ ↦ ⟨A,d⟩⟩
    · exact ⟨0,0,0,fun h ↦ False.elim (hs h)⟩
  choose u F W H using all
  let D (t : ℝ) := defect (F t) (W t)
  have bounds (s r : ℝ) (hs : s ∈ axis) (hr : r ∈ axis) (h : s ≤ r) :
      0.3*(r-s) ≤ D s - D r ∧ D s - D r ≤ 520*(r-s) :=
    data.secant (H s hs).1 (H r hr).1 (H s hs).2 (H r hr).2 h
  have lc : LipschitzOnWith 520 D axis := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |D x - D y| ≤ (520:ℝ) * |x-y|
    rcases le_total x y with hxy|hyx
    · obtain ⟨lo,hi⟩ := bounds x y hx hy hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hxy),abs_le]
      constructor <;> linarith
    · obtain ⟨lo,hi⟩ := bounds y x hy hx hyx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx),abs_le]
      constructor <;> linarith
  have lo : -7.06e-40 ≤ D b₀ ∧ D b₀ ≤ -6.99e-40 :=
    data.central_sign (H _ centre_mem).1 (H _ centre_mem).2
  have left := (bounds _ _ axis_mem centre_mem (axis_bounds centre_mem).1).1
  have ends : (0:ℝ) ∈ Icc (D b₀) (D 0.160103) := by
    have test : (0.3:ℝ)*(b₀-0.160103) > 7.06e-40 := by norm_num [b₀]
    exact ⟨by linarith only [lo.2],by linarith only [lo.1,left,test]⟩
  have sub : Icc (0.160103:ℝ) b₀ ⊆ axis := Icc_subset_Icc_right (axis_bounds centre_mem).2
  obtain ⟨z,hz,hD⟩ := intermediate_value_Icc' (axis_bounds centre_mem).1
    (lc.continuousOn.mono sub) ends
  exact ⟨u z,z,F z,W z,(H _ (sub hz)).1,(H _ (sub hz)).2,hD⟩

theorem unique (S : Solution a s f w) (T : Solution b r g q) :
    a = b ∧ s = r ∧ f = g ∧ w = q := by
  have er : s = r := by
    obtain ⟨A,d,H⟩ := S
    obtain ⟨B,e,K⟩ := T
    rcases le_total s r with hs|hr
    · have l := (data.secant A B d e hs).1
      linarith only [H,K,hs,l]
    · have l := (data.secant B A e d hr).1
      linarith only [H,K,hr,l]
  subst r
  obtain ⟨rfl,rfl⟩ := data.dual.base.unique S.1 T.1
  exact ⟨rfl,rfl,rfl,(data.dual.exists_unique S.1).unique S.2.1 T.2.1⟩

theorem value_unique : ∃! c, Value c := by
  obtain ⟨a,s,f,w,S⟩ := data.solve
  refine ⟨mass a f,⟨a,s,f,w,S,rfl⟩,?_⟩
  rintro _ ⟨b,r,g,q,T,rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data.unique S T
  rfl

theorem number_spec : Value number ∧ ∀ c, Value c → c = number := by
  have H : Value number := Classical.epsilon_spec data.value_unique.exists
  exact ⟨H,fun _ h ↦ data.value_unique.unique h H⟩

theorem strong (S : Solution a s f w) (B : Candidate b r g) :
    mass a f + 0.45*(b-a)^2 ≤ mass b g := by
  have E := (data.support S.1 B S.2.1).1
  rwa [S.2.2,zero_mul,add_zero] at E

/-- The extra moment test fixes the sides of both rational centres. -/
theorem locate (S : Solution a s f w) :
    0 < a-a₀ ∧ a-a₀ < 8e-40 ∧ 0 < b₀-s ∧ b₀-s < 2.36e-39 ∧
    |mass a f-centre| < 3.07e-43 := by
  obtain ⟨u,F,A,_⟩ := data.dual.base.existence centre_mem
  obtain ⟨V,d⟩ := (data.dual.exists_unique A).exists
  obtain ⟨L,U⟩ := data.central_sign A d
  have E := S.2.2
  have hs : s < b₀ := lt_of_not_ge fun h ↦ by
    have H := (data.secant A S.1 d S.2.1 h).1
    linarith only [U,E,h,H]
  obtain ⟨l,r⟩ := data.change_defect S.1 A S.2.1 d hs.le
  have low := (data.secant S.1 A S.2.1 d hs.le).1
  obtain ⟨ha,_,hm⟩ := data.dual.base.central.error A
  refine ⟨by linarith only [U,E,r,(abs_le.mp ha).1], by linarith only [L,E,l,(abs_le.mp ha).2],
    sub_pos.mpr hs, by linarith only [low,E,L],?_⟩
  have left := (data.support A S.1 d).1
  have right := data.strong S A
  have C : (defect F V)^2 ≤ (7.06e-40:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨L,by linarith only [U]⟩) 2
  refine abs_lt.mpr ⟨?_,?_⟩
  · linarith only [left,sq_nonneg (0.9*(a-u)+defect F V), C, (abs_le.mp hm).1]
  · linarith only [right,sq_nonneg (u-a),(abs_le.mp hm).2]

theorem enclosure :
    0 < number ∧ number ≤ 1.56101782110330 ∧
    |number-printed| < 3.2e-43 ∧ |number^2-printedSq| < 1.3e-42 := by
  obtain ⟨a,s,f,w,S,H⟩ := data.number_spec.1
  rw [H]
  exact rounding (data.locate S).2.2.2.2

end Arc
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Arc.solve
#print axioms Ruler170.Stationary.Arc.unique
#print axioms Ruler170.Stationary.Arc.number_spec
#print axioms Ruler170.Stationary.Arc.enclosure
