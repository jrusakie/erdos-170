module

public import Ruler170.RapidLattice
public import Mathlib.Data.Int.Interval

/-! Counting the keys of a packed rational curve, endpoint flags included. -/

@[expose] public section
namespace Ruler170.Rapid.Construct.Footprint
open Exact

def key (j : Gate) := (j.cut.x,j.cut.closed)

def Packed (f : Curve) : Prop := (f.map key).Nodup

theorem merge_key (i : Gate) (f : Curve) {a : ℚ × Bool} (h : a ∈ (Curve.merge i f).map key) :
    a = key i ∨ a ∈ f.map key := by
  induction f with
  | nil => simpa [Curve.merge] using h
  | cons j f ih =>
    rw [Curve.merge] at h
    split at h
    · exact .inr h
    rw [List.map_cons,List.mem_cons] at h ⊢
    rcases h with p | p
    · exact .inr (.inl p)
    exact (ih p).imp_right Or.inr

theorem Packed.merge {f : Curve} (h : Packed f) (i : Gate) :
    Packed (Curve.merge i f) := by
  induction f with
  | nil => simp [Packed,Curve.merge]
  | cons j f ih =>
    rw [Curve.merge]
    split
    · exact h
    next e =>
      rw [Packed,List.map_cons,List.nodup_cons] at h ⊢
      refine ⟨?_,ih h.2⟩
      intro q
      rcases merge_key i f q with z|z
      · exact e ⟨congrArg Prod.fst z.symm,congrArg Prod.snd z.symm⟩
      exact h.1 z

theorem packed_pack (f : Curve) : Packed f.pack := by
  induction f with
  | nil => exact List.nodup_nil
  | cons i f h => exact h.merge i

theorem Fits.degree {s : ℚ} {J k : ℕ} {f : Curve} (h : Fits s J k f) :
    degreeBound f ≤ k := by
  induction f with
  | nil => exact Nat.zero_le _
  | cons c f ih =>
    obtain ⟨⟨_,u⟩,v⟩ := Fits.cons.mp h
    rw [degreeBound,max_le_iff]
    exact ⟨(Nat.le_add_right _ _).trans u,ih v⟩

def capacity (k : ℕ) := (2*k+1)^2*2

theorem Fits.count {s : ℚ} {J k : ℕ} {f : Curve} (h : Fits s J k f)
    (pos : 0 < J) (p : Packed f) : f.length ≤ capacity k := by
  let I := Finset.Icc (-(k:ℤ)) k
  let bins := (I ×ˢ I) ×ˢ (Finset.univ : Finset Bool)
  let render : (ℤ × ℤ) × Bool → ℚ × Bool :=
    fun z ↦ (((z.1.1:ℚ)+z.1.2*s)/J,z.2)
  have incl : (f.map key).toFinset ⊆ bins.image render := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨i,j,a,b,e⟩ := (h c hc).1
    refine Finset.mem_image.mpr ⟨((i,j),c.cut.closed),?_,?_⟩
    · simp only [bins,I,Finset.mem_product,Finset.mem_Icc,Finset.mem_univ,and_true]
      omega
    change (((i:ℚ)+j*s)/J,c.cut.closed) = (c.cut.x,c.cut.closed)
    have P : 0 < (J:ℚ) := by exact_mod_cast pos
    rw [← e,mul_div_cancel_left₀ _ P.ne']
  have N : I.card = 2*k+1 := by unfold I; rw [Int.card_Icc]; omega
  have B : bins.card = capacity k := by
    rw [show bins = (I ×ˢ I) ×ˢ (Finset.univ : Finset Bool) from rfl,
      Finset.card_product,Finset.card_product,N,capacity,pow_two,
      show (Finset.univ : Finset Bool).card = 2 by decide]
  have H := (Finset.card_le_card incl).trans (Finset.card_image_le.trans_eq B)
  rwa [List.toFinset_card_of_nodup p,List.length_map] at H

end Ruler170.Rapid.Construct.Footprint
#print axioms Ruler170.Rapid.Construct.Footprint.Fits.count
