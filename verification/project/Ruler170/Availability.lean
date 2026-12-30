module

public import Ruler170.Spacing

/-!
# Individual readings and guarantees on every group of four

The mask of available numerators can be evaluated on rational inputs.
One missing numerator can suppress each of two neighbouring digits.
-/

@[expose] public section
open Finset SparseRulers.Reference
namespace Ruler170.Balanced

def missing (B : ℕ → Option ℤ) (n : ℕ) :=
  (range 4).filter (fun i => B (n+i) = none)

/-- The domain specifies which calls have a certified accuracy. -/
structure Reads (B : ℕ → Option ℤ) (domain : ℕ → Prop) : Prop where
  entry : ∀ n k, domain n → B n = some k → k = (Arithmetic.u n:ℤ)
  digit : ∀ n k, domain n → domain (n+1) → signed B n = some k → k = Arithmetic.delta n
  four : ∀ n, (∀ i ≤ 3, domain (n+i)) → (missing B n).card ≤ 1
  signs : ∀ n, (∀ i ≤ 4, domain (n+i)) → (missing (signed B) n).card ≤ 2

theorem availability {B : ℕ → Option ℤ} {D : ℕ → Prop}
    (entry : ∀ n k, D n → B n = some k → k = (Arithmetic.u n:ℤ))
    (sep : ∀ n d, 1 ≤ d → d ≤ 3 → D n → D (n+d) → B n = none → B (n+d) ≠ none) :
    Reads B D := by
  have four (n : ℕ) (e : ∀ i ≤ 3, D (n+i)) : (missing B n).card ≤ 1 := by
    have H (i j : ℕ) (hi : i ∈ missing B n) (hj : j ∈ missing B n) : j ≤ i := by
      obtain ⟨u,p⟩ := mem_filter.mp hi
      obtain ⟨v,q⟩ := mem_filter.mp hj
      rw [mem_range] at u v
      by_contra! h
      have eq : n+i+(j-i) = n+j := by omega
      exact sep (n+i) (j-i) (by omega) (by omega) (e i (by omega))
        (by rw [eq]; exact e j (by omega)) p (by rw [eq]; exact q)
    exact card_le_one.mpr (fun i hi j hj => le_antisymm (H j i hj hi) (H i j hi hj))
  refine ⟨entry,?_,four,?_⟩
  · intro n k e f eq
    unfold signed at eq
    split at eq
    · rename_i u v h g
      rw [← Option.some.inj eq,entry n u e h,entry (n+1) v f g]
      rfl
    contradiction
  intro n e
  have S : missing (signed B) n ⊆ missing B n ∪ missing B (n+1) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp hi
    rw [mem_union]
    by_cases h : B (n+i) = none
    · exact Or.inl (mem_filter.mpr ⟨u,h⟩)
    right
    refine mem_filter.mpr ⟨u,?_⟩
    rw [show n+1+i = n+i+1 by omega]
    cases P : B (n+i) <;> cases Q : B (n+i+1) <;> simp_all only [signed,not_true_eq_false,
      reduceCtorEq]
  apply (card_le_card S).trans
  refine (card_union_le _ _).trans (add_le_add (four n (fun i hi => e i (by omega)))
    (four (n+1) ?_))
  intro i hi
  rw [show n+1+i = n+(i+1) by omega]
  exact e _ (by omega)

theorem sample {A : ℕ → ℝ} {D : ℕ → Prop}
    (h : ∀ n, D n → |A (n+12)-rulerConstant| < (1/2:ℝ)^(n+12)) : Reads (readAt A) D :=
  availability (fun n _ hn => reported (scaled (h n hn)))
    (fun n d hd he hn hm => separated hd he (scaled (h n hn)) (scaled (h (n+d) hm)))

theorem unbounded {A : ℕ → ℝ} (h : ∀ n, |A n-rulerConstant| < (1/2:ℝ)^n) :
    Reads (readAt A) (fun _ => True) :=
  sample (fun n _ => h (n+12))

theorem fixed {a : ℚ} {depth : ℕ} (h : |(a:ℝ)-rulerConstant| < (1/2:ℝ)^(depth+12)) :
    Reads (readAt (fun _ => a)) (fun n => n ≤ depth) := by
  have E : readAt (fun _ => a) = readAt (fun _ => (a:ℝ)) :=
    funext (fun n => (read_cast (fun _ => a) n).symm)
  rw [E]
  apply sample
  intro n hn
  exact h.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.add_le_add_right hn 12))

end Ruler170.Balanced
#print axioms Ruler170.Balanced.unbounded
#print axioms Ruler170.Balanced.fixed
