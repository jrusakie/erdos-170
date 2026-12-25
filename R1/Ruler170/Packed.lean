/-
Copyright 2026 Nicolas Fernando Martini, Apache-2.0.
Adapted from AutocorrRulers/Packed.lean at 46529002aa9eb167ed71b7ffe0e2e73f70f68da8.
Changes in this distribution: Lean 4.24 imports, parameters and namespace. Added explicit beta reductions.
See licenses/Martini-LICENSE, licenses/Martini-NOTICE.
-/
import Mathlib.Tactic

/-! # Kernel-checkable arithmetic for 256 lanes of 64 bits -/
namespace Ruler170.Packed
set_option maxHeartbeats 1500000
open Finset
def B : ℕ := 2^64
def S : ℕ := 10^6
/-- The high and low `2^d` lanes of a packed number, by shifts: `hi x d = x / B ^ (2 ^ d)` and
`lo x d = x % B ^ (2 ^ d)` (lemmas `hi_eq` and `lo_eq`). The kernel checks below only ever
shift, multiply and subtract; a division by a large power of `B` is the same shift. -/
def hi (x : ℕ) (d : ℕ) : ℕ := x >>> (64 * 2 ^ d)
def lo (x : ℕ) (d : ℕ) : ℕ := x - B ^ (2 ^ d) * hi x d

lemma hi_eq (x d : ℕ) : hi x d = x / B ^ (2 ^ d) := by
  simp only [hi, Nat.shiftRight_eq_div_pow, B, pow_mul]

lemma lo_eq (x d : ℕ) : lo x d = x % B ^ (2 ^ d) := by
  rw [lo, hi_eq]
  exact Nat.sub_eq_of_eq_add ((Nat.div_add_mod x (B ^ (2 ^ d))).symm.trans (add_comm _ _))
def P (n : ℕ) (v : ℕ → ℕ) : ℕ := ∑ i ∈ range n, v i * B^i
def R (n : ℕ) (v : ℕ → ℕ) : ℕ := ∑ i ∈ range n, v i * B^(n-1-i)
lemma bpos : 0 < B := by decide

lemma split (n m : ℕ) (v : ℕ → ℕ) :
    P (n+m) v = P n v + B^n * P m (fun i => v (n+i)) := by
  unfold P
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  ring

lemma bound {n : ℕ} {v : ℕ → ℕ} (h : ∀ i < n, v i < B) : P n v < B^n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have ha := Nat.mul_le_mul_right (B^n) (show v n + 1 ≤ B from h n (by omega))
    rw [add_mul,one_mul,mul_comm B] at ha
    unfold P at *
    rw [sum_range_succ,pow_succ]
    omega

def ok : ℕ → ℕ → ℕ → Bool
  | 0, m, x => Nat.ble m x
  | d+1, m, x => ok d m (lo x d) && ok d m (hi x d)

lemma ok_sound (d m : ℕ) (v : ℕ → ℕ) (h : ∀ i < 2^d, v i < B)
    (ht : ok d m (P (2^d) v) = true) : ∀ i < 2^d, m ≤ v i := by
  induction d generalizing v with
  | zero =>
    simp [ok,P] at ht
    simpa using ht
  | succ d ih =>
    rw [pow_succ,mul_two] at h ht ⊢
    have hl := bound (n := 2^d) (v := v) (fun i hi => h i (by omega))
    rw [split] at ht
    simp only [ok,lo_eq,hi_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ (pow_pos bpos _),Nat.div_eq_of_lt hl,zero_add,Bool.and_eq_true] at ht
    intro i hi
    by_cases hc : i < 2^d
    · exact ih v (fun j hj => h j (by omega)) ht.1 i hc
    · have he := ih (fun j => v (2^d+j)) (fun j hj => h _ (by omega)) ht.2
        (i-2^d) (by omega)
      dsimp only at he
      rwa [Nat.add_sub_of_le (by omega : 2^d ≤ i)] at he

def rev : ℕ → ℕ → ℕ
  | 0, x => x
  | d+1, x => B ^ (2 ^ d) * rev d (lo x d) + rev d (hi x d)
lemma rev_sound (d : ℕ) (v : ℕ → ℕ) (h : ∀ i < 2^d, v i < B) :
    rev d (P (2^d) v) = R (2^d) v := by
  induction d generalizing v with
  | zero => simp [P,R,rev]
  | succ d ih =>
    rw [pow_succ,mul_two] at h ⊢
    have hl := bound (n := 2^d) (v := v) (fun i hi => h i (by omega))
    rw [split]
    simp only [rev,lo_eq,hi_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ (pow_pos bpos _),Nat.div_eq_of_lt hl,zero_add]
    rw [ih v (fun i hi => h i (by omega)),ih (fun j => v (2^d+j)) (fun i hi => h _ (by omega))]
    unfold R
    rw [sum_range_add,mul_sum]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show 2^d+2^d-1-i=2^d+(2^d-1-i) by omega,pow_add]
      ring
    · apply sum_congr rfl
      intro i hi
      rw [show 2^d+2^d-1-(2^d+i)=2^d-1-i by omega]

def corr (n : ℕ) (v w : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ range (n-k), v i * w (i+k)

lemma convolution {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 256) (v w : ℕ → ℕ)
    (hv : ∀ i < n, v i ≤ S) (hw : ∀ i < n, w i ≤ S) :
    R n v * P n w / B^(n-1) = P n (corr n v w) := by
  let low := fun i => v i * B^(n-1-i) * P i w
  have he : R n v * P n w = (∑ i ∈ range n, low i) + B^(n-1) * P n (corr n v w) := by
    have hs : P n (corr n v w) =
        ∑ i ∈ range n, v i * P (n-i) (fun k => w (i+k)) := by
      let F := fun i k => v i * w (i+k) * B^k
      have aux (i : ℕ) (g : ℕ → ℕ) :
          ∑ k ∈ range (n-i), g k = ∑ k ∈ range n, if k+i<n then g k else 0 := by
        rw [← sum_filter]
        have hr : (range n).filter (fun k => k+i<n) = range (n-i) := by
          ext x; simp; omega
        rw [hr]
      unfold P corr
      simp only [sum_mul,mul_sum]
      calc
        _ = ∑ k ∈ range n, ∑ i ∈ range n, if i+k<n then F i k else 0 := by
          apply sum_congr rfl
          intro k _
          exact aux k (fun i => F i k)
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i _
          rw [aux i]
          apply sum_congr rfl
          intro k _
          dsimp [F]
          rw [Nat.add_comm k i,mul_assoc]
    rw [hs,mul_sum,← sum_add_distrib]
    unfold R
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hw' : P n w = P i w + B^i * P (n-i) (fun k => w (i+k)) := by
      simpa only [Nat.add_sub_of_le hi'.le] using split i (n-i) w
    rw [hw',mul_add]
    dsimp [low]
    have hpow : B^(n-1) = B^(n-1-i)*B^i := by rw [← pow_add]; congr 1; omega
    rw [hpow];ring
  have hlow : ∑ i ∈ range n, low i < B^(n-1) := by
    have hh : ∑ i ∈ range n, low i ≤ ∑ _i ∈ range n, ∑ _j ∈ range n, S*S*B^(n-2) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      dsimp [low,P]
      rw [mul_sum]
      refine le_trans (b := ∑ _j ∈ range i, S*S*B^(n-2)) ?_ ?_
      · apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        rw [mul_mul_mul_comm,← pow_add]
        exact Nat.mul_le_mul (Nat.mul_le_mul (hv i hi') (hw j (by omega)))
          (Nat.pow_le_pow_right bpos (by omega))
      · apply sum_le_sum_of_subset_of_nonneg (range_mono hi'.le)
        intros; exact Nat.zero_le _
    simp only [sum_const,card_range,smul_eq_mul] at hh
    refine lt_of_le_of_lt hh ?_
    have hnn : n * (n * (S*S)) < B :=
      lt_of_le_of_lt (Nat.mul_le_mul hn' (Nat.mul_le_mul_right _ hn')) (by decide)
    have hmul := Nat.mul_lt_mul_of_pos_right hnn (pow_pos bpos (n-2))
    rw [← pow_succ' B,show n-2+1=n-1 by omega] at hmul
    simpa only [mul_assoc] using hmul
  rw [he,Nat.add_mul_div_left _ _ (pow_pos bpos _),Nat.div_eq_of_lt hlow,zero_add]

end Ruler170.Packed

namespace Ruler170.Packed
set_option maxHeartbeats 1500000
open Finset
def dec (a i : ℕ) := (a / B^i) % B
lemma enc_dec (a n : ℕ) : P n (dec a) + B^n * (a / B^n) = a := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have he := Nat.mod_add_div (a / B^n) B
    unfold P dec at *
    rw [sum_range_succ,pow_succ,← Nat.div_div_eq_div_mul]
    have hh := congrArg (fun x : ℕ => B^n * x) he
    dsimp only at hh
    rw [mul_add] at hh
    rw [mul_comm (_ % _) _,add_assoc,mul_assoc,hh,ih]

def pairOK : ℕ → ℕ → ℕ → Bool
  | 0,x,y => Nat.ble x y && Nat.ble y S
  | d+1,x,y => pairOK d (lo x d) (lo y d) && pairOK d (hi x d) (hi y d)

lemma pair_sound (d : ℕ) (v w : ℕ → ℕ) (h : ∀ i < 2^d, v i < B)
    (g : ∀ i < 2^d, w i < B) (ht : pairOK d (P (2^d) v) (P (2^d) w) = true) :
    ∀ i < 2^d, v i ≤ w i ∧ w i ≤ S := by
  induction d generalizing v w with
  | zero =>
    simp [pairOK,P] at ht
    simpa using ht
  | succ d ih =>
    rw [pow_succ,mul_two] at h g ht ⊢
    have hl := bound (n := 2^d) (v := v) (fun i hi => h i (by omega))
    have hr := bound (n := 2^d) (v := w) (fun i hi => g i (by omega))
    rw [split,split _ _ w] at ht
    simp only [pairOK,lo_eq,hi_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (pow_pos bpos _),Nat.div_eq_of_lt hl,Nat.div_eq_of_lt hr,
      zero_add,Bool.and_eq_true] at ht
    intro i hi
    by_cases hc : i < 2^d
    · exact ih v w (fun j hj => h j (by omega)) (fun j hj => g j (by omega)) ht.1 i hc
    · have he := ih (fun j => v (2^d+j)) (fun j => w (2^d+j))
        (fun j hj => h _ (by omega)) (fun j hj => g _ (by omega)) ht.2 (i-2^d) (by omega)
      dsimp only at he
      rwa [Nat.add_sub_of_le (by omega : 2^d ≤ i)] at he

lemma mass_mod (n : ℕ) (v : ℕ → ℕ) (hn : n ≤ 256) (h : ∀ i < n, v i ≤ S) :
    P n v % (B-1) = ∑ i ∈ range n, v i := by
  have he : P n v ≡ (∑ i ∈ range n, v i) [MOD B-1] := by
    induction n with
    | zero => simp [P]; rfl
    | succ n ih =>
      have hi := ih (by omega) (fun i hi => h i (by omega))
      have hb : B ≡ 1 [MOD B-1] := by decide
      have hh := Nat.ModEq.mul_left (v n) (hb.pow n)
      unfold P at *
      rw [sum_range_succ,sum_range_succ]
      exact hi.add (by simpa using hh)
  have ht : ∑ i ∈ range n, v i < B-1 := by
    calc
      _ ≤ ∑ _i ∈ range n, S := sum_le_sum (fun i hi => h i (mem_range.mp hi))
      _ = n*S := by simp
      _ ≤ 256*S := Nat.mul_le_mul_right _ hn
      _ < _ := by decide
  exact Eq.trans he (Nat.mod_eq_of_lt ht)

lemma pAdd (n : ℕ) (v w : ℕ → ℕ) :
    P n (fun i => v i + w i) = P n v + P n w := by simp [P,add_mul,sum_add_distrib]
lemma pMul (n c : ℕ) (v : ℕ → ℕ) :
    P n (fun i => c * v i) = c * P n v := by simp [P,mul_sum,mul_assoc]
lemma corr_bd {n : ℕ} (_hn : n ≤ 256) (v w : ℕ → ℕ)
    (hv : ∀ i < n, v i ≤ S) (hw : ∀ i < n, w i ≤ S) (k : ℕ) :
    corr n v w k ≤ 256*(S*S) := by
  calc
    _ ≤ ∑ _i ∈ range (n-k), S*S := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact Nat.mul_le_mul (hv i (by omega)) (hw _ (by omega))
    _ = (n-k)*(S*S) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

lemma pNext {n : ℕ} (v : ℕ → ℕ) (_hn : 0 < n) (h0 : v 0 < B) (he : v n = 0) :
    P n (fun i => v (i+1)) = P n v / B := by
  have hh := split 1 n v
  rw [add_comm 1 n,show P (n+1) v = P n v by simp [P,sum_range_succ,he]] at hh
  rw [hh]
  simp only [show P 1 v = v 0 by simp [P],pow_one,Nat.add_mul_div_left _ _ bpos,
    Nat.div_eq_of_lt h0,zero_add,add_comm 1]
end Ruler170.Packed
