module

public import Ruler170.FocusTile
public import Ruler170.Cones

/-! Convención única de los saltos. En la medida original se cierran
las ventanas de .18, .20 y .22. En ambas medidas se cierra el punto 1.
No se divide ninguna masa atómica entre dos celdas. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

def closedAt (b : Bool) (k : ℕ) :=
  k == 4000 || b && (k == 720 || k == 800 || k == 880)

noncomputable section

def edge (k : ℕ) : ℝ := (k:ℝ)/4000

def prefixSet (b : Bool) (k : ℕ) :=
  if closedAt b k then Icc 0 (edge k) else Ico 0 (edge k)

def strip (b : Bool) (i k : ℕ) := prefixSet b k \ prefixSet b i

theorem prefix_meas (b : Bool) (k : ℕ) : MeasurableSet (prefixSet b k) := by
  unfold prefixSet
  split
  · exact measurableSet_Icc
  exact measurableSet_Ico

theorem strip_meas (b : Bool) (i k : ℕ) : MeasurableSet (strip b i k) :=
  (prefix_meas b k).diff (prefix_meas b i)

theorem prefix_small (b : Bool) (k : ℕ) : Ico 0 (edge k) ⊆ prefixSet b k := by
  unfold prefixSet
  split
  · exact Ico_subset_Icc_self
  exact Subset.rfl

theorem prefix_large (b : Bool) (k : ℕ) : prefixSet b k ⊆ Icc 0 (edge k) := by
  unfold prefixSet
  split
  · exact Subset.rfl
  exact Ico_subset_Icc_self

theorem prefix_zero (b : Bool) : prefixSet b 0 = ∅ := by
  have t : closedAt b 0 = false := by cases b <;> decide
  simp [prefixSet,t,edge]

theorem prefix_one (b : Bool) : prefixSet b 4000 = Icc 0 1 := by
  rw [prefixSet,ite_eq_left (show closedAt b 4000 = true from rfl)]
  norm_num [edge]

theorem edge_strict : StrictMono edge := fun _ _ h ↦
  div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

theorem prefix_mono (b : Bool) : Monotone (prefixSet b) := by
  intro i k h
  rcases h.eq_or_lt with rfl|e
  · exact Subset.rfl
  intro x hx
  obtain ⟨l,r⟩ := prefix_large b i hx
  exact prefix_small b k ⟨l,r.trans_lt (edge_strict e)⟩

theorem strip_large (b : Bool) (i k : ℕ) : strip b i k ⊆ Icc (edge i) (edge k) := by
  rintro x ⟨h,n⟩
  obtain ⟨l,r⟩ := prefix_large b k h
  exact ⟨le_of_not_gt (fun t ↦ n (prefix_small b i ⟨l,t⟩)),r⟩

structure Slot (b : Bool) (x : ℝ) (i : ℕ) : Prop where
  bound : i < 4000
  location : x ∈ Icc (edge i) (edge (i+1))
  cut : ∀ k, x ∈ prefixSet b k ↔ i < k

theorem assigned (b : Bool) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : ∃ i, Slot b x i := by
  classical
  have e : ∃ k, x ∈ prefixSet b k := ⟨4000,by rwa [prefix_one]⟩
  let n := Nat.find e
  have u : x ∈ prefixSet b n := Nat.find_spec e
  have r : n ≤ 4000 := Nat.find_min' e (by rwa [prefix_one])
  have l : n ≠ 0 := by
    intro eq
    rw [eq,prefix_zero] at u
    exact u
  have v (k : ℕ) : x ∈ prefixSet b k ↔ n-1 < k := by
    constructor
    · intro a
      have c : n ≤ k := Nat.find_min' e a
      omega
    exact fun m ↦ prefix_mono b (show n ≤ k by omega) u
  refine ⟨n-1,by omega,?_,v⟩
  constructor
  · by_contra! a
    exact (lt_irrefl _) ((v _).mp (prefix_small b _ ⟨h.1,a⟩))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact (prefix_large b n u).2

theorem Slot.place_at {b : Bool} {x : ℝ} {i : ℕ} (e : Slot b x i) :
    ∃ (j k : ℕ) (u v : ℝ), j < 1000 ∧ k < 4 ∧ i=4*j+k ∧ 0 ≤ u ∧ 0 ≤ v ∧
      u+v=1 ∧ (k:ℝ) ≤ 4*v ∧ 4*v ≤ (k:ℝ)+1 ∧ place j v=x := by
  obtain ⟨hi,⟨l,r⟩,_⟩ := e
  let j := i/4
  let k := i%4
  have a : i=4*j+k := by unfold j k; omega
  have t : k < 4 := Nat.mod_lt _ (by decide)
  have g : (i:ℝ) = 4*(j:ℝ)+k := by exact_mod_cast a
  unfold edge at l r
  rw [Nat.cast_add,Nat.cast_one] at r
  refine ⟨j,k,1-(1000*x-j),1000*x-j,by omega,t,a,?_,?_,by ring,?_,?_,?_⟩
  · have z : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    linarith only [r,g,z]
  · linarith only [l,g,Nat.cast_nonneg (α := ℝ) k]
  · linarith only [l,g]
  · linarith only [r,g]
  · unfold place
    ring

end
end Ruler170.Focus
open Ruler170.Focus
#print axioms assigned
#print axioms Slot.place_at
