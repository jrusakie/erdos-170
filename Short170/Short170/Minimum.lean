module

public import Short170.Model

/-! # The finite minimum and the hypothesis of the tower -/
@[expose] public section
open Finset AutocorrRulers.CarryFolding
namespace Erdos170

theorem mem_exact (N : ℕ) (A : Finset ℕ) :
    A ∈ PerfectRulersLengthN N ↔ IsCompleteRestrictedRuler N A ∧ A.Nonempty := by
  rw [PerfectRulersLengthN, mem_filter,mem_powerset]
  constructor
  · rintro ⟨hb,hd⟩
    obtain ⟨z,hz,_⟩ := hd 0 (by simp)
    refine ⟨⟨fun x hx => Nat.le_of_lt_succ (mem_range.mp (hb hx)),?_⟩,⟨z,hz⟩⟩
    intro k hk hk'
    obtain ⟨x,hx,y,hy,he⟩ := hd k (mem_range.mpr (by omega))
    exact ⟨x,hx,(show x+k=y by omega).symm ▸ hy⟩
  · rintro ⟨⟨hb,hd⟩,z,hz⟩
    refine ⟨fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hb x hx)),?_⟩
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl|h
    · exact ⟨z,hz,z,hz,(Nat.sub_self _).symm⟩
    obtain ⟨x,hx,hy⟩ := hd k h (Nat.le_of_lt_succ (mem_range.mp hk))
    exact ⟨x,hx,x+k,hy,by omega⟩

theorem min_card (N : ℕ) (A : Finset ℕ) (h : A ∈ PerfectRulersLengthN N) : F N ≤ A.card :=
  min'_le _ _ (mem_image.mpr ⟨A,h,rfl⟩)

theorem minimizer (N : ℕ) : ∃ A : Finset ℕ, IsCompleteRestrictedRuler N A ∧ A.card = F N := by
  have hm : F N ∈ (PerfectRulersLengthN N).image card := min'_mem _ _
  obtain ⟨A,hA,h⟩ := mem_image.mp hm
  exact ⟨A,((mem_exact ..).mp hA).1,h⟩

theorem at_zero : F 0 = 1 := by
  have h : F 0 ∈ (PerfectRulersLengthN 0).image card := min'_mem _ _
  obtain ⟨A,hA,he⟩ := mem_image.mp h
  obtain ⟨⟨hb,_⟩,z,hz⟩ := (mem_exact ..).mp hA
  have ha : A={z} := by
    ext x
    rw [mem_singleton]
    exact ⟨fun hx => le_antisymm ((hb x hx).trans (Nat.zero_le _)) ((hb z hz).trans (Nat.zero_le _)),
      fun h => h.symm ▸ hz⟩
  rw [← he, ha, card_singleton]

theorem F_le {N : ℕ} (hn : 0 < N) {A : Finset ℕ} (h : IsCompleteRestrictedRuler N A) :
    F N ≤ A.card := by
  obtain ⟨x,hx,_⟩ := h.2 1 le_rfl hn
  exact min_card N A ((mem_exact ..).mpr ⟨h,⟨x,hx⟩⟩)

end Erdos170
