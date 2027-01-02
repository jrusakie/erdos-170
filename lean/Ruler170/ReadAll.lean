module

public import Ruler170.TwoSides

/-!
# The original integer series through sign 331

A small binary tree checks only the margins of the rational interval.
All inequalities are between natural numbers. The proof uses the first
100 digits of the mass and no data from the stationary series.
-/

@[expose] public section
open SparseRulers.Reference

namespace Ruler170.Bands
open Stationary

def decimal : ℕ := 15610178211032992034381358678503554035819193116616322848211588752847767704832974733100177208633419958

def unit100 : ℕ := 10^100

def nearest (x n : ℕ) := (2^n*x + unit100/2)/unit100

def old (n : ℕ) := nearest decimal n

def sign (n : ℕ) : ℤ := (old (n+1):ℤ) - 2*old n

/-- After clearing denominators the upper error is 1/(128s).
The lower error is at most either 3/50 or 2^24/s. -/
def Margins (s k x d : ℕ) : Prop :=
  128*s*(s*(x+1))+d ≤ 64*s*(2*k+1)*d ∧
  ((50*k+3)*d ≤ 50*s*x+25*d ∨ (2*k*s+2*2^24)*d ≤ 2*s*s*x+s*d)

instance (s k x d : ℕ) : Decidable (Margins s k x d) := by
  unfold Margins
  infer_instance

/-- Least significant trit first. Subtract one after extracting each trit. -/
def ternary : ℕ := 39947369274726792018162711690827298461106525763999244217188604143253568906975359066722407305510673236341599225972404424027248303233246384823060709155441883266

def trit (n : ℕ) := (ternary/3^n)%3

def Row (n : ℕ) := Margins (2^n) (old n) decimal unit100 ∧
  (n < 331 → old (n+1) + 1 = 2*old n + trit n)

instance (n : ℕ) : Decidable (Row n) := by
  unfold Row
  infer_instance

def tree : ℕ → ℕ → Bool
  | 0,n => if n ≤ 331 then decide (Row n) else true
  | h+1,n => tree h n && tree h (n+2^h)

theorem partition (d i n : ℕ) (lo : i ≤ n) (hi : n < i + 2^d)
    (u : n ≤ 331) (h : tree d i = true) :
    Row n := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero] at hi
    have e : i = n := by omega
    subst i
    simpa [tree,u] using h
  | succ d ih =>
    rw [pow_succ] at hi
    rw [tree,Bool.and_eq_true] at h
    rcases lt_or_ge n (i+2^d) with g|g
    · exact ih i lo g h.1
    · exact ih (i+2^d) g (by omega) h.2

theorem certificate : tree 9 0 = true := by decide +kernel

/-- The lower endpoint and upper endpoint would round differently at
index 332. The first 100 decimal places alone run out here. -/
theorem boundary :
    old 331 = 6828674721214778459181101386258191917575226075383635992661955019591358249174092228337504705561157268 ∧
    nearest (decimal+1) 332 = old 332 + 1 := by decide +kernel

theorem trit_eq (n : ℕ) (h : n < 331) : sign n = (trit n:ℤ)-1 := by
  have E := (partition 9 0 n (Nat.zero_le _) (by omega) h.le certificate).2 h
  unfold sign
  omega

noncomputable section

theorem correct {s k x d : ℕ} (a : Margins s k x d) (hs : 0 < (s:ℝ))
    (hd : 0 < (d:ℝ)) {c : ℝ} (l : (x:ℝ)/d < c) (u : c < ((x:ℝ)+1)/d)
    {z : ℕ} (p : (z:ℝ)-s*c < 1/2+1/(128*s)) (q : (s:ℝ)*c-z < 1/2+min (3/50) (2^24/(s:ℝ))) :
    z = k := by
  obtain ⟨A,B⟩ := a
  have E : 128*(s:ℝ)*(s*(x+1))+d ≤ 64*s*(2*k+1)*d := by exact_mod_cast A
  have e : (s:ℝ)*(((x:ℝ)+1)/d)+1/(128*s) ≤ k+1/2 := by
    field_simp
    linarith only [E]
  have f : (k:ℝ)+min (3/50) (2^24/(s:ℝ)) ≤ s*((x:ℝ)/d)+1/2 := by
    rcases B with G|G
    · have R : (50*(k:ℝ)+3)*d ≤ 50*s*x+25*d := by exact_mod_cast G
      refine (add_le_add_right (min_le_left _ _) _).trans ?_
      field_simp
      linarith only [R]
    · have R : (2*(k:ℝ)*s+2*2^24)*d ≤ 2*s*s*x+s*d := by exact_mod_cast G
      refine (add_le_add_right (min_le_right _ _) _).trans ?_
      field_simp
      linarith only [R]
  have a₁ : (z:ℝ) < k+1 := by linarith only [e,p,mul_lt_mul_of_pos_left u hs]
  have a₂ : (k:ℝ) < z+1 := by linarith only [f,q,mul_lt_mul_of_pos_left l hs]
  have b : z < k+1 ∧ k < z+1 := by exact_mod_cast And.intro a₁ a₂
  omega

theorem all_terms (E : Envelope) (p : Places rulerConstant) :
    (∀ n ≤ 331, Arithmetic.u n = old n) ∧ (∀ n < 331, Arithmetic.delta n = sign n) := by
  have H (n : ℕ) (hn : n ≤ 331) : Arithmetic.u n = old n := by
    have h := partition 9 0 n (Nat.zero_le _) (by omega) hn certificate
    have T : ((2^n:ℕ):ℝ) = 2^n := by simp
    have A := E n
    rw [← T] at A
    refine correct h.1 (by positivity) (by norm_num [unit100]) ?_ ?_ A.1 A.2
    · rw [show (decimal:ℝ)/unit100 = mass100 by norm_num [decimal,unit100,mass100]]
      exact p.1
    · rw [show ((decimal:ℝ)+1)/unit100 = mass100+1e-100 by norm_num [decimal,unit100,mass100]]
      exact p.2.1
  refine ⟨H,fun n h => ?_⟩
  rw [Arithmetic.delta,H n h.le,H (n+1) h]
  rfl

end

end Ruler170.Bands

#print axioms Ruler170.Bands.certificate
#print axioms Ruler170.Bands.boundary
#print axioms Ruler170.Bands.trit_eq
#print axioms Ruler170.Bands.all_terms
