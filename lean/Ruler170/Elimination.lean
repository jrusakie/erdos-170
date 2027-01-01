module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact elimination of finitely many zero-mean constraints

No topological assumption on the test functions or on the underlying set.
For a positive and a nonpositive value of the next coordinate, take their
cross combination. This sets that coordinate to zero and preserves the
other zero integrals on the product of the two restricted measures.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Quadrature

variable {ι : Type}

/-- Closed under nonnegative linear combinations with first coefficient positive. -/
def Stable (S : (ι → ℝ) → Prop) : Prop :=
  ∀ x y, S x → S y → ∀ p q : ℝ, 0 < p → 0 ≤ q → S (fun j ↦ p*x j + q*y j)

private theorem vanishes_or_splits {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (I : Integrable f μ) (H : (∫ x, f x ∂μ) = 0) :
    (∀ᵐ x ∂μ, f x = 0) ∨ (μ {x | 0 < f x} ≠ 0 ∧ μ {x | 0 < f x}ᶜ ≠ 0) := by
  by_cases a : μ {x | 0 < f x} = 0
  · have l : 0 ≤ᵐ[μ] -f := by
      filter_upwards [show ∀ᵐ x ∂μ, ¬ 0 < f x from ae_iff.mpr (by simpa using a)] with x hx
      exact neg_nonneg.mpr (le_of_not_gt hx)
    have z := (integral_eq_zero_iff_of_nonneg_ae l I.neg).mp (by rw [integral_neg',H,neg_zero])
    exact Or.inl (z.mono fun x hx ↦ neg_eq_zero.mp hx)
  by_cases b : μ {x | 0 < f x}ᶜ = 0
  · have l : 0 ≤ᵐ[μ] f := (show ∀ᵐ x ∂μ, 0 < f x from ae_iff.mpr b).mono fun _ e ↦ e.le
    exact Or.inl ((integral_eq_zero_iff_of_nonneg_ae l I).mp H)
  exact Or.inr ⟨a,b⟩

private theorem pieces {α : Type} [MeasurableSpace α] {μ : Measure α} {A : Set α}
    {f : α → ℝ} (m : MeasurableSet A) (i : Integrable f μ) (h : (∫ x, f x ∂μ) = 0) :
    (∫ x in Aᶜ, f x ∂μ) = -∫ x in A, f x ∂μ := by
  have E := integral_add_measure (i.restrict (s := A)) (i.restrict (s := Aᶜ))
  rw [restrict_add_restrict_compl m,h] at E
  exact eq_neg_of_add_eq_zero_right E.symm

theorem eliminate (s : Finset ι) :
    ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ], μ univ ≠ 0 →
    ∀ (f : α → ι → ℝ) (S : (ι → ℝ) → Prop), Stable S →
    (∀ᵐ x ∂μ, S (f x)) → (∀ j, Measurable fun x ↦ f x j) →
    (∀ j, Integrable (fun x ↦ f x j) μ) → (∀ j ∈ s, (∫ x, f x j ∂μ) = 0) →
    ∃ v, S v ∧ ∀ j ∈ s, v j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α _ μ _ h f S _ U _ _ _
    have : NeZero μ := ⟨fun e ↦ h (by rw [e]; rfl)⟩
    obtain ⟨x,hx⟩ := U.exists
    exact ⟨f x,hx,by simp⟩
  | @insert k s _ ih =>
    intro α _ μ _ h f S T U m I H
    let V := fun x ↦ S x ∧ x k = 0
    have Z : Stable V := by
      intro x y a b p q e d
      exact ⟨T _ _ a.1 b.1 p q e d,by simp [a.2,b.2]⟩
    suffices E : ∃ v, V v ∧ ∀ j ∈ s, v j = 0 by
      obtain ⟨v,⟨a,b⟩,e⟩ := E
      exact ⟨v,a,by simpa only [Finset.forall_mem_insert] using And.intro b e⟩
    have K := H k (Finset.mem_insert_self k s)
    have L (j : ι) (hj : j ∈ s) := H j (Finset.mem_insert_of_mem hj)
    rcases vanishes_or_splits (I k) K with B|⟨u,v⟩
    · exact ih μ h f V Z (U.and B) m I L
    let A := {x | 0 < f x k}
    have M : MeasurableSet A := measurableSet_lt measurable_const (m k)
    let σ := μ.restrict A
    let τ := μ.restrict Aᶜ
    have h' : (σ.prod τ) univ ≠ 0 := by
      rw [← univ_prod_univ,prod_prod]
      unfold σ τ
      rw [restrict_apply_univ,restrict_apply_univ]
      exact mul_ne_zero u v
    let g := fun (z : α × α) (j : ι) ↦ f z.1 k*f z.2 j - f z.1 j*f z.2 k
    have J (j : ι) : Integrable (fun z ↦ g z j) (σ.prod τ) :=
      ((I k).restrict.mul_prod (I j).restrict).sub ((I j).restrict.mul_prod (I k).restrict)
    refine ih (σ.prod τ) h' g V Z ?_ ?_ J ?_
    · have X : ∀ᵐ x ∂σ, 0 < f x k ∧ S (f x) :=
        (ae_restrict_mem M).and (ae_restrict_of_ae U)
      have Y : ∀ᵐ y ∂τ, ¬ 0 < f y k ∧ S (f y) :=
        (ae_restrict_mem M.compl).and (ae_restrict_of_ae U)
      filter_upwards [quasiMeasurePreserving_fst.ae X,quasiMeasurePreserving_snd.ae Y] with z l r
      refine ⟨?_,sub_self _⟩
      have W := T _ _ r.2 l.2 _ _ l.1 (neg_nonneg.mpr (le_of_not_gt r.1))
      simpa only [g,neg_mul,sub_eq_add_neg,mul_comm (f z.1 _)] using W
    · intro j
      exact ((m k).comp measurable_fst |>.mul ((m j).comp measurable_snd)).sub
        ((m j).comp measurable_fst |>.mul ((m k).comp measurable_snd))
    intro j hj
    unfold g σ τ
    rw [integral_sub ((I k).restrict.mul_prod (I j).restrict) ((I j).restrict.mul_prod (I k).restrict),
      integral_prod_mul (fun x ↦ f x k) (fun x ↦ f x j),
      integral_prod_mul (fun x ↦ f x j) (fun x ↦ f x k),
      pieces M (I k) K,pieces M (I j) (L j hj)]
    ring

end Ruler170.Quadrature
#print axioms Ruler170.Quadrature.eliminate
