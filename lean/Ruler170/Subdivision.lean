module

public import Ruler170.Casteljau

/-!
# Integer bisection and a certificate on a subinterval

Lengths are in units of 1/32 of a bin. Uniform leaves are allowed at
any depth, including where the search prunes at a running bound.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Bernstein

abbrev Data := ℕ → ℤ
def row (p : Data) : Row := fun i ↦ p i
def halve (p : Data) (i : ℕ) := (p i+p (i+1))/2
def rounded : ℕ → Data → ℤ
  | 0,p => p 0
  | n+1,p => rounded n (halve p)
def low (p : Data) (i : ℕ) := rounded i p
def high (n : ℕ) (p : Data) (i : ℕ) := rounded (n-i) (fun j ↦ p (i+j))

theorem rounded_le (n : ℕ) (p : Data) : (rounded n p:ℝ) ≤ atZero n (1/2) (row p) := by
  induction n generalizing p with
  | zero => exact le_rfl
  | succ n ih =>
    rw [atZero,rounded]
    refine (ih _).trans (mono (by constructor <;> norm_num) ?_)
    intro i _
    have E : 2*halve p i ≤ p i+p (i+1) := by unfold halve; omega
    have H : 2*row (halve p) i ≤ row p i+row p (i+1) := by unfold row; exact_mod_cast E
    rw [advance]
    linarith only [H]

theorem low_bound (n : ℕ) (p : Data) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    atZero n x (row (low p)) ≤ atZero n (x/2) (row p) := by
  rw [← bisect_left]
  exact mono h fun i _ ↦ rounded_le i p

theorem high_bound (n : ℕ) (p : Data) {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    atZero n x (row (high n p)) ≤ atZero n ((1+x)/2) (row p) := by
  rw [← bisect_right]
  exact mono h fun i _ ↦ rounded_le (n-i) (fun j ↦ p (i+j))

inductive Proof (n : ℕ) (b : ℤ) : Data → ℝ → ℝ → Prop
  | leaf {p l r} (h : ∀ i ≤ n, b ≤ p i) : Proof n b p l r
  | branch {p l r}
      (a : l < 16 → Proof n b (low p) (2*l) (min 32 (2*r)))
      (c : 16 < r → Proof n b (high n p) (max 0 (2*l-32)) (2*r-32)) :
      Proof n b p l r

theorem Proof.lower {n : ℕ} {p : Data} {b : ℤ} {l r : ℝ} (h : Proof n b p l r)
    (x : ℝ) (u : x ∈ Icc (0:ℝ) 1) (a : l < r) (v : 32*x ∈ Icc l r) :
    b ≤ atZero n x (row p) := by
  induction h generalizing x with
  | @leaf p l r k =>
    rw [← constant_row n x (b:ℝ)]
    exact mono u fun i hi ↦ Int.cast_le.mpr (k i hi)
  | @branch p l r _ _ L R =>
    obtain ⟨hl,hr⟩ := v
    obtain ⟨hx,hy⟩ := u
    by_cases q : l < 16 ∧ x ≤ 1/2
    · obtain ⟨a₀,x₀⟩ := q
      have g : 2*x ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have m := L a₀ (2*x) g (lt_min (by linarith) (by linarith))
        ⟨by linarith,le_min (by linarith) (by linarith)⟩
      simpa only [mul_div_cancel_left₀ x (by norm_num : (2:ℝ) ≠ 0)]
        using m.trans (low_bound _ _ g)
    have z : 16 < r ∧ 1/2 ≤ x := by
      push Not at q
      rcases lt_or_ge l 16 with h|h
      · have := q h
        constructor <;> linarith
      constructor <;> linarith
    have g : 2*x-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [z.2],by linarith⟩
    have m := R z.1 (2*x-1) g (max_lt (by linarith [z.1]) (by linarith))
      ⟨max_le (by linarith [z.2]) (by linarith),by linarith⟩
    simpa only [show (1+(2*x-1))/2 = x by ring] using m.trans (high_bound _ _ g)

end Ruler170.Bernstein
#print axioms Ruler170.Bernstein.Proof.lower
