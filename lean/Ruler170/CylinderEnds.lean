module

public import Ruler170.CylinderRows

/-!
# A heavy extreme row follows from the last lag

No hypothesis is made about the distribution within either extreme.
Reversal is a bijection on directed pairs.
-/

@[expose] public section
open MeasureTheory Measure Finset
open scoped ENNReal NNReal
noncomputable section
namespace Ruler170.Cylinder
open SparseRulers Histogram Ruler170.Bands Ruler170.Dual

def fiber {ι : Type*} [Fintype ι] (site : ι → ℕ) (d : ℕ) :=
  univ.filter (fun i ↦ site i = d)

variable {ι : Type*} [Fintype ι] {h w : ℕ} {site : ι → ℕ} (H : Counts h w site)
include H

theorem ends : w ≤ (fiber site h).card * (fiber site 0).card := by
  classical
  have E : univ.filter (fun p : ι × ι ↦ (site p.1:ℤ)-site p.2 = h) ⊆
      (fiber site h) ×ˢ (fiber site 0) := by
    intro p hp
    have d := (mem_filter.mp hp).2
    have u := H.1 p.1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,
      mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  rw [← card_product]
  exact (H.2 h le_rfl).trans (card_le_card E)

theorem signed (d : ℤ) (l : -(h:ℤ) ≤ d) (r : d ≤ h) :
    w ≤ Histogram.multiplicity site d := by
  cases d with
  | ofNat d => exact H.2 d (Int.ofNat_le.mp r)
  | negSucc d =>
    change w ≤ Histogram.multiplicity site (-((d+1:ℕ):ℤ))
    rw [Histogram.multiplicity_neg]
    exact H.2 _ (by omega)

theorem reverse : Counts h w (fun x ↦ h-site x) := by
  classical
  refine ⟨fun _ ↦ Nat.sub_le ..,fun d e ↦ ?_⟩
  have E : univ.filter (fun p : ι × ι ↦ (((h-site p.1:ℕ):ℤ))-((h-site p.2:ℕ):ℤ) = d) =
      univ.filter (fun p : ι × ι ↦ (site p.1:ℤ)-site p.2 = -(d:ℤ)) := by
    ext p
    have l := H.1 p.1
    have r := H.1 p.2
    simp only [mem_filter,mem_univ,true_and]
    omega
  unfold Histogram.multiplicity
  rw [E]
  exact signed H _ (by omega) (by omega)

theorem oriented : ∃ f : ι → ℕ, Counts h w f ∧ w ≤ (fiber f h).card^2 := by
  have E := ends H
  rcases le_total (fiber site 0).card (fiber site h).card with l|l
  · exact ⟨site,H,E.trans (by rw [sq]; gcongr)⟩
  have A : fiber (fun x ↦ h-site x) h = fiber site 0 := by
    ext x
    have X := H.1 x
    simp only [fiber,mem_filter,mem_univ,true_and]
    omega
  refine ⟨_,reverse H,?_⟩
  rw [A,sq]
  exact E.trans (by gcongr)

end Ruler170.Cylinder
#print axioms Ruler170.Cylinder.oriented
