module

public import Ruler170.ReadLater

/-!
# Missed numerators are separated on a logarithmic scale

A half integer multiplied by a positive power of two is an integer.
This remains useful if the first approximation error, after the same
multiplication, is still small compared with one half.
-/

@[expose] public section
open SparseRulers.Reference Finset

namespace Ruler170.Bands

private theorem scale_error {n d : ℕ} (h : d+28 ≤ n) :
    (2:ℝ)^d * (2^25/2^n) ≤ 1/8 := by
  have E := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  rw [pow_add] at E
  field_simp
  linarith only [E]

theorem separated_half {m n : ℕ} {a b : ℤ} {c : ℝ} (lt : n < m)
    (lo : 28 ≤ n) (small : m+28 ≤ 2*n)
    (p : |(2:ℝ)^n*c - (a+1/2:ℝ)| < 2^25/2^n)
    (q : |(2:ℝ)^m*c - (b+1/2:ℝ)| < 2^25/2^m) : False := by
  let d := m-n-1
  let z : ℤ := 2^(d+1)*a+2^d
  have ed : n+(d+1) = m := by unfold d; omega
  have E : (2:ℝ)^(d+1)*((2:ℝ)^n*c - (a+1/2:ℝ)) = 2^m*c - z := by
    rw [← ed,pow_add]
    unfold z
    push_cast
    rw [pow_succ]
    ring
  have P := (mul_lt_mul_of_pos_left p (by positivity : 0 < (2:ℝ)^(d+1))).trans_le
    (scale_error (n := n) (d := d+1) (by omega))
  rw [← abs_of_pos (by positivity : 0 < (2:ℝ)^(d+1))] at P
  rw [← abs_mul,E] at P
  have M : (2:ℝ)^25/2^m ≤ 1/8 := by
    simpa using scale_error (n := m) (d := 0) (by omega)
  have X := abs_lt.mp P
  have Y := abs_lt.mp (q.trans_le M)
  have R : (b:ℝ) < z ∧ (z:ℝ) < b+1 := by constructor <;> linarith only [X,Y]
  have F : b < z ∧ z < b+1 := by exact_mod_cast R
  omega

/-- After a verified prefix, the distance between two consecutive failures
grows at least linearly in the first index. The default begins at 332. -/
def Rare (B : ℕ → Option ℤ) (d : ℕ := 304) : Prop :=
  (∀ n, B n = none → 28 + d ≤ n) ∧
  ∀ n m, n < m → B n = none → B m = none → 2*n < m+28

theorem rare {A : ℕ → ℝ} (h : ∀ n, |A n-rulerConstant| < (1/2:ℝ)^n) :
    Rare (read A) := by
  refine ⟨fun _ e => (unknown h e).1,?_⟩
  intro n m lt f g
  obtain ⟨lo,a,p⟩ := unknown h f
  obtain ⟨_,b,q⟩ := unknown h g
  exact lt_of_not_ge (fun e => separated_half lt (by omega) e p q)

def misses (B : ℕ → Option ℤ) (N : ℕ) := (range N).filter (fun n => B n = none)

def stop (k : ℕ) (d : ℕ := 304) := 28 + d * 2^k

variable {d : ℕ}

theorem stop_succ (k : ℕ) : stop (k+1) d + 28 = 2 * stop k d := by
  simp only [stop,pow_succ]
  ring

variable {B : ℕ → Option ℤ}

theorem bin (r : Rare B d) (k : ℕ) :
    ((Ico (stop k d) (stop (k+1) d)).filter (fun n => B n = none)).card ≤ 1 := by
  have L (i j : ℕ) (u : i ∈ (Ico (stop k d) (stop (k+1) d)).filter (fun n => B n = none))
      (v : j ∈ (Ico (stop k d) (stop (k+1) d)).filter (fun n => B n = none)) : j ≤ i := by
    obtain ⟨a,b⟩ := mem_filter.mp u
    obtain ⟨c,g⟩ := mem_filter.mp v
    rw [mem_Ico] at a c
    by_contra! h
    have := r.2 i j h b g
    have := stop_succ (d := d) k
    omega
  exact card_le_one.mpr (fun i a j b => le_antisymm (L j i b a) (L i j a b))

theorem count_until (r : Rare B d) (k : ℕ) : (misses B (stop k d)).card ≤ k := by
  induction k with
  | zero =>
    have H : misses B (stop 0 d) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i e
      obtain ⟨a,b⟩ := mem_filter.mp e
      have l : i < 28+d := by simpa only [stop,pow_zero,mul_one] using mem_range.mp a
      exact l.not_ge (r.1 i b)
    simp [H]
  | succ k ih =>
    have S : misses B (stop (k+1) d) ⊆ misses B (stop k d) ∪
        (Ico (stop k d) (stop (k+1) d)).filter (fun n => B n = none) := by
      intro i e
      obtain ⟨a,b⟩ := mem_filter.mp e
      rw [mem_union]
      rcases lt_or_ge i (stop k d) with h|h
      · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr h,b⟩)
      exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,mem_range.mp a⟩,b⟩)
    exact (card_le_card S).trans ((card_union_le _ _).trans (add_le_add ih (bin r k)))

theorem count_signs {N k : ℕ} (r : Rare B d) (e : N < stop k d) :
    (misses (Balanced.signed B) N).card ≤ 2*k := by
  let S := misses B (stop k d)
  have u : misses (Balanced.signed B) N ⊆ S ∪ S.image Nat.pred := by
    intro i hi
    obtain ⟨p,q⟩ := mem_filter.mp hi
    have l := mem_range.mp p
    rw [mem_union]
    by_cases f : B i = none
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (l.trans e),f⟩)
    have g : B (i+1) = none := by
      cases X : B i <;> cases Y : B (i+1) <;> simp_all only [Balanced.signed,not_true_eq_false,
        reduceCtorEq]
    exact Or.inr (mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩,rfl⟩)
  have m : S.card ≤ k := count_until r k
  rw [two_mul]
  exact (card_le_card u).trans ((card_union_le _ _).trans (add_le_add m (card_image_le.trans m)))

end Ruler170.Bands

#print axioms Ruler170.Bands.rare
#print axioms Ruler170.Bands.count_until
#print axioms Ruler170.Bands.count_signs
