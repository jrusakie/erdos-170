module

public import Ruler170.WeightAccuracy
public import Mathlib.Data.Fintype.Pi

/-!
# A finite formula using only natural numbers

A word of length m+1 has a head and a nondecreasing tail. At every
positive shift its sum of products must be at least m³. The cost is
the sum of its entries. The entry bound follows from an explicit word.
-/

@[expose] public section
open Finset (range)
namespace Ruler170.Weights

abbrev Digit (m : ℕ) := Fin (2*m^2+1)
abbrev Word (m : ℕ) := Digit m × (Fin m → Digit m)

def tail {m : ℕ} (u : Word m) (i : ℕ) := if h : i < m then (u.2 ⟨i,h⟩).val else 0
def cost {m : ℕ} (u : Word m) := total m u.1.val (tail u)
def words (m : ℕ) : Finset (Word m) :=
  Finset.univ.filter (fun u ↦ Valid m u.1.val (tail u))
def costs (m : ℕ) : Finset ℕ := (words m).image cost

theorem member {m : ℕ} {u : Word m} : u ∈ words m ↔ Valid m u.1.val (tail u) := by
  simp only [words,Finset.mem_filter,Finset.mem_univ,true_and]

def flat (m : ℕ) : Word m :=
  (⟨m^2,by omega⟩,fun _ ↦ ⟨m,by cases m <;> nlinarith⟩)

theorem flat_tail {m i : ℕ} (hi : i < m) : tail (flat m) i = m := by
  rw [tail,dite_eq_left hi]
  rfl

theorem flat_mem (m : ℕ) : flat m ∈ words m := by
  rw [member]
  constructor
  · intro i hi j hj _
    rw [flat_tail (Finset.mem_range.mp hi),flat_tail (Finset.mem_range.mp hj)]
  intro j hj
  rw [tally,flat_tail (Finset.mem_range.mp hj)]
  exact (show m^3 ≤ m^2*m by rw [pow_succ]).trans (Nat.le_add_right _ _)

theorem flat_cost (m : ℕ) : cost (flat m) = 2*m^2 := by
  unfold cost total
  have H : (∑ i ∈ range m, tail (flat m) i) = ∑ _i ∈ range m, m :=
    Finset.sum_congr rfl (fun i hi ↦ flat_tail (Finset.mem_range.mp hi))
  rw [H,Finset.sum_const,Finset.card_range,smul_eq_mul]
  change m^2 + m*m = _
  ring

theorem available (m : ℕ) : (costs m).Nonempty :=
  ⟨cost (flat m),Finset.mem_image_of_mem _ (flat_mem _)⟩

def minimum (m : ℕ) := (costs m).min' (available m)

theorem optimal {m : ℕ} {u : Word m} (hu : u ∈ words m) : minimum m ≤ cost u :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)

theorem attained (m : ℕ) : ∃ u : Word m, Valid m u.1.val (tail u) ∧ cost u = minimum m := by
  obtain ⟨u,h,e⟩ := Finset.mem_image.mp (Finset.min'_mem (costs m) (available m))
  exact ⟨u,member.mp h,e⟩

theorem cap (m : ℕ) : minimum m ≤ 2*m^2 :=
  (optimal (flat_mem m)).trans_eq (flat_cost m)

theorem package {m A : ℕ} {v : ℕ → ℕ} (a : A ≤ 2*m^2) (b : ∀ i < m, v i ≤ 2*m^2) :
    ∃ u : Word m, u.1.val = A ∧ ∀ i < m, tail u i = v i := by
  refine ⟨(⟨A,Nat.lt_succ_iff.mpr a⟩,fun i ↦ ⟨v i,Nat.lt_succ_iff.mpr (b i i.isLt)⟩),rfl,?_⟩
  intro i hi
  rw [tail,dite_eq_left hi]

theorem Valid.minimum_le {m A : ℕ} {v : ℕ → ℕ} (h : Valid m A v) :
    minimum m ≤ total m A v := by
  by_cases lim : total m A v ≤ 2*m^2
  swap
  · exact (cap m).trans (le_of_not_ge lim)
  have a : A ≤ 2*m^2 := (Nat.le_add_right _ _).trans lim
  have b (i : ℕ) (hi : i < m) : v i ≤ 2*m^2 :=
    (Finset.single_le_sum (f:=v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)).trans
      ((Nat.le_add_left _ _).trans lim)
  obtain ⟨u,e,g⟩ := package a b
  have cost_eq : cost u = total m A v := by
    rw [cost,total,total,e]
    exact congrArg (A+·) (Finset.sum_congr rfl fun i hi ↦ g i (Finset.mem_range.mp hi))
  rw [← cost_eq]
  apply optimal
  rw [member,e]
  constructor
  · intro i hi j hj ij
    rw [g i (Finset.mem_range.mp hi),g j (Finset.mem_range.mp hj)]
    exact h.1 i hi j hj ij
  intro j hj
  have p := h.2 j hj
  refine p.trans_eq ?_
  rw [tally,tally,g j (Finset.mem_range.mp hj),pairs,pairs]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [g i (by omega),g (i+(j+1)) (by omega)]

end Ruler170.Weights
#print axioms Ruler170.Weights.minimum
#print axioms Ruler170.Weights.attained
#print axioms Ruler170.Weights.Valid.minimum_le
