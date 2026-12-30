module

public import Ruler170.FocusSelection
public import Ruler170.ReferenceMeasure
public import AllSpans

/-!
# A single equation without a prescribed window

Any measurable solution determines a feasible measure. Its value at one
gives the reciprocal of the atom. Boundedness follows first and then
continuity on the closed interval, including both endpoints.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Contact
open Stationary

def Shape (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ 0 < f 1 ∧
  ∀ t, f t = (Icc (0:ℝ) 1).indicator (fun x ↦ f 1 * max 0 (1 - phi f x)) t

def cost (f : ℝ → ℝ) : ℝ := (f 1)⁻¹ + ∫ t in Icc (0:ℝ) 1, f t

def costs : Set ℝ := cost '' {f | Shape f}

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem Shape.off (F : Shape f) (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) : f x = 0 :=
  (F.2.2 x).trans (indicator_of_notMem hx _)

theorem Shape.inside (F : Shape f) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    f x = f 1 * max 0 (1-phi f x) := (F.2.2 x).trans (indicator_of_mem hx _)

theorem Shape.nonneg (F : Shape f) (x : ℝ) : 0 ≤ f x := by
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [F.inside x hx]
    exact mul_nonneg F.2.1.le (le_max_left _ _)
  exact (F.off x hx).ge

theorem Shape.trial (F : Shape f) : Profile.Trial (f 1)⁻¹ f := by
  refine ⟨(inv_pos.mpr F.2.1).le,⟨F.1,⟨f 1,fun x ↦ ?_⟩,F.off⟩,F.nonneg⟩
  rw [abs_of_nonneg (F.nonneg x)]
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · have P : 0 ≤ phi f x := integral_nonneg fun t ↦ mul_nonneg (F.nonneg _) (F.nonneg _)
    calc
      f x = f 1 * max 0 (1-phi f x) := F.inside x hx
      _ ≤ f 1 * 1 := mul_le_mul_of_nonneg_left (max_le zero_le_one (sub_le_self _ P)) F.2.1.le
      _ = f 1 := mul_one _
  rw [F.off _ hx]
  exact F.2.1.le

theorem Shape.feasible (F : Shape f) : SparseRulers.Feasible (Profile.measure (f 1)⁻¹ f) := by
  have E (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1 ≤ (f 1)⁻¹ * f t + phi f t := by
    have H := congrArg (fun v ↦ (f 1)⁻¹ * v) (F.inside t ht)
    change (f 1)⁻¹ * f t = (f 1)⁻¹ * (f 1 * max 0 (1-phi f t)) at H
    rw [inv_mul_cancel_left₀ F.2.1.ne'] at H
    rw [H]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  have P (t : ℝ) := mul_nonneg (inv_pos.mpr F.2.1).le (F.nonneg t)
  apply F.trial.feasible
  rintro t ⟨l,r⟩
  rcases le_total 0 t with s|s
  · linarith only [E t ⟨s,r⟩,P (-t)]
  have H := E (-t) ⟨neg_nonneg.mpr s,by linarith only [l]⟩
  rw [Profile.phi_even] at H
  linarith only [H,P t]

theorem Shape.cost_eq (F : Shape f) : cost f = mass (f 1)⁻¹ f := by
  rw [cost,setIntegral_eq_integral_of_forall_compl_eq_zero F.off]
  rfl

theorem Shape.mass_eq (F : Shape f) :
    (Profile.measure (f 1)⁻¹ f).real (Icc 0 1) = cost f :=
  F.trial.mass.trans F.cost_eq.symm

theorem from_profile (P : Profile a b f) (W : 1-2*b < 2*a^2) :
    Shape f ∧ (f 1)⁻¹ = a := by
  have z : phi f 1 = 0 := by
    have E (x : ℝ) : f x * f (x+1) = 0 := by
      by_cases k : b ≤ x
      · rw [P.off (x+1) (fun u ↦ by linarith only [k,u.2,P.start]),mul_zero]
      rw [P.off x (fun u ↦ k u.1),zero_mul]
    simp only [phi,E,integral_zero]
  have e : f 1 = a⁻¹ := by
    rw [← one_div,eq_div_iff P.atom.ne',mul_comm]
    simpa only [z,add_zero] using P.eqn 1 ⟨by linarith only [P.half],le_rfl⟩
  refine ⟨⟨P.measurable,e.symm ▸ inv_pos.mpr P.atom,?_⟩,by rw [e,inv_inv]⟩
  intro t
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem ht]
    rcases le_or_gt b t with k|k
    · have h : 1-phi f t = a*f t := by linarith only [P.eqn t ⟨k,ht.2⟩]
      rw [h,max_eq_right (mul_nonneg P.atom.le (P.nonneg _)),e,inv_mul_cancel_left₀ P.atom.ne']
    rw [max_eq_left (sub_nonpos.mpr (P.phi_lower W ht.1 k.le)),mul_zero]
    exact P.off t (fun h ↦ k.not_ge h.1)
  rw [indicator_of_notMem ht]
  exact P.trial.piece.off t ht

theorem Shape.continuous (F : Shape f) : ContinuousOn f (Icc (0:ℝ) 1) := by
  have C : Continuous (fun t ↦ f 1 * max 0 (1-phi f t)) :=
    continuous_const.mul (continuous_const.max (continuous_const.sub F.trial.piece.continuous_phi))
  exact C.continuousOn.congr fun t ht ↦ F.inside t ht

theorem Shape.upper (F : Shape f) : SparseRulers.Reference.rulerConstant ≤ cost f := by
  have : IsFiniteMeasure (Profile.measure (f 1)⁻¹ f) := F.trial.finite
  exact (SparseRulers.Reference.rulerConstant_le_mass _ F.feasible).trans_eq F.mass_eq

open Exact

theorem attained {h w : ℝ → ℝ} (S : Solution a b h w) :
    Shape h ∧ cost h = Short.answer := by
  obtain ⟨H,z⟩ := from_profile S.1.profile (Profile.window S.1.atom (axis_bounds S.1.start).1)
  refine ⟨H,?_⟩
  rw [H.cost_eq,z]
  exact Short.solution_mass S

/-- Without minimization the equation has a whole interval of distinct solutions. -/
theorem family : ∃ F : ↥axis → ℝ → ℝ, (∀ s, Shape (F s)) ∧ StrictMono (fun s ↦ F s 1) := by
  let T := Enclose.verified_residuals.narrow.toTables.arc
  have H (s : ↥axis) : ∃ x v, Candidate x s.val v := by
    obtain ⟨x,v,A,_⟩ := T.dual.base.existence s.property
    exact ⟨x,v,A⟩
  choose x F A using H
  have E (s : ↥axis) := from_profile (A s).profile (Profile.window (A s).atom (axis_bounds (A s).start).1)
  refine ⟨F,fun s ↦ (E s).1,?_⟩
  intro s r hsr
  have h : s.val < r.val := hsr
  have d := (T.slope.ordered (A s) (A r) h.le).1
  have e : x r < x s := by linarith only [h,d]
  rw [← (E r).2,← (E s).2] at e
  exact (inv_lt_inv₀ (E r).1.2.1 (E s).1.2.1).mp e

theorem many : ∃ f g : ℝ → ℝ, Shape f ∧ Shape g ∧ f 1 < g 1 := by
  obtain ⟨F,H,I⟩ := family
  let s : ↥axis := ⟨0.160103,axis_mem⟩
  let r : ↥axis := ⟨0.160297,by norm_num [axis]⟩
  exact ⟨F s,F r,H s,H r,I (show s < r from (by norm_num : (0.160103:ℝ) < 0.160297))⟩

end Ruler170.Contact
#print axioms Ruler170.Contact.Shape.feasible
#print axioms Ruler170.Contact.Shape.continuous
#print axioms Ruler170.Contact.Shape.upper
#print axioms Ruler170.Contact.from_profile
#print axioms Ruler170.Contact.attained
#print axioms Ruler170.Contact.family
#print axioms Ruler170.Contact.many
