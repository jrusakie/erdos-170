module

public import Ruler170.RapidCovering
public import Ruler170.RapidReader

/-! La suma, el recorte, la reflexión y la convolución respetan la rejilla
de bisección. Una convolución suma las longitudes máximas de las listas. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Control
open Enclose Jets

def Shape (n k : ℕ) (s : Sheet) : Prop :=
  ∀ j ∈ s, (2:ℤ)^n ∣ j.1 ∧ j.2.length ≤ k

theorem times_size (p q : Row) : (times p q).length ≤ p.length + q.length := by
  induction p generalizing q with
  | nil => simp [times]
  | cons a p ih =>
    rw [times,add_len,max_le_iff]
    have H := ih (0::q)
    simp only [mul,List.length_map,List.length_cons] at H ⊢
    omega

theorem enc_size (p : Row) (i : ℕ) : (encode p i).length = p.length := by
  induction p generalizing i <;> simp [encode, *]

theorem dec_size (d : ℕ) (p : Row) (i : ℕ) : (decode d p i).length = p.length := by
  induction p generalizing i <;> simp [decode, *]

theorem exp_size (d : ℕ) (p : Row) (i : ℕ) : (expand d i p).length = p.length := by
  induction p generalizing i <;> simp [expand, *]

theorem turn_size (p : Row) : (turn p).length = p.length := by
  induction p <;> simp [turn,mul, *]

namespace Shape
variable {n k m : ℕ} {u v : Sheet}

theorem cons {a : Knot} :
    Shape n k (a::u) ↔ ((2:ℤ)^n ∣ a.1 ∧ a.2.length ≤ k) ∧ Shape n k u := by
  simp only [Shape,List.forall_mem_cons]

theorem nil : Shape n k [] := by simp [Shape]

theorem mono (U : Shape n k u) (h : k ≤ m) : Shape n m u :=
  fun i a ↦ ⟨(U i a).1,(U i a).2.trans h⟩

theorem append (U : Shape n k u) (V : Shape n k v) : Shape n k (u++v) := by
  intro i h
  exact (List.mem_append.mp h).elim (U i) (V i)

theorem scaled (U : Shape n k u) (a : ℤ) : Shape n k (Chart.scaled a u) := by
  intro i h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simpa only [mul,List.length_map] using U j hj

theorem crop (U : Shape n k u) {l : ℤ} (h : (2:ℤ)^n ∣ l) :
    Shape n k (Chart.allAt l u) := by
  induction u with
  | nil => exact nil
  | cons a u ih =>
    rw [Chart.allAt,cons]
    obtain ⟨⟨d,r⟩,s⟩ := cons.mp U
    refine ⟨⟨?_,r⟩,ih s⟩
    change (2:ℤ)^n ∣ max l a.1
    rcases max_choice l a.1 with e|e
    · rwa [e]
    rwa [e]

theorem reflect (U : Shape n k u) : Shape n k (Chart.invert u) := by
  intro i h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simpa only [dvd_neg,mul,List.length_map,turn_size] using U j hj

theorem lift (U : Shape n k u) : Shape n k (u.map liftKnot) := by
  intro i h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simpa only [liftKnot,enc_size,translate_len] using U j hj

theorem lower (U : Shape n k u) (d : ℕ) : Shape n k (u.map (lowerKnot d)) := by
  intro i h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simpa only [lowerKnot,dec_size,translate_len] using U j hj

theorem gather (U : Shape n k u) (a : Knot) (D : (2:ℤ)^n ∣ a.1) (L : a.2.length ≤ k) :
    Shape n k (collect a u) := by
  induction u with
  | nil => exact cons.mpr ⟨⟨D,L⟩,nil⟩
  | cons b u ih =>
    obtain ⟨B,Q⟩ := cons.mp U
    rw [collect]
    split
    · exact cons.mpr ⟨⟨D,by rw [add_len]; exact max_le L B.2⟩,Q⟩
    exact cons.mpr ⟨B,ih Q⟩

theorem unite (U : Shape n k u) : Shape n k (unionAt u) := by
  induction u with
  | nil => exact nil
  | cons a u ih =>
    obtain ⟨⟨h,l⟩,q⟩ := cons.mp U
    exact (ih q).gather a h l

theorem pair (U : Shape n k u) (V : Shape n m v) : Shape n (k+m) (pairs u v) := by
  intro i h
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact ⟨dvd_add (U a ha).1 (V b hb).1,(times_size _ _).trans (Nat.add_le_add (U a ha).2 (V b hb).2)⟩

theorem expanded (U : Shape n k u) (D c S : ℕ) : Shape n k (fromRows D c S u).list := by
  intro i h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  simpa only [exp_size] using U j hj

end Shape
end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.Shape.pair
#print axioms Ruler170.Rapid.Control.Shape.unite
