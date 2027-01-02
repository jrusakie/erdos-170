module

public import Ruler170.TapVoid

/-! Concatenación de paquetes, repetición del sesgo y colas nulas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open Ruler170.Gram.Digits

def splice (q n x y : ℕ) := x%q^n + q^n*y

theorem at_low (q x : ℕ) {n i : ℕ} (h : i < n) :
    Gram.Digits.digit q (x%q^n) i = Gram.Digits.digit q x i := by
  rw [subword,subword,Nat.mod_mod_of_dvd _ (pow_dvd_pow q (show i+1 ≤ n from h))]

theorem low_splice (q x y : ℕ) {n i : ℕ} (h : i < n) :
    Gram.Digits.digit q (splice q n x y) i = Gram.Digits.digit q x i := by
  rw [← at_low q (splice q n x y) h,splice,Nat.add_mul_mod_self_left,Nat.mod_mod,at_low q x h]

theorem at_high (q x n j : ℕ) :
    Gram.Digits.digit q (x/q^n) j = Gram.Digits.digit q x (n+j) := by
  rw [Gram.Digits.digit,Gram.Digits.digit,Nat.div_div_eq_div_mul,pow_add]

theorem high_splice {q : ℕ} (p : 0 < q) (x y n j : ℕ) :
    Gram.Digits.digit q (splice q n x y) (n+j) = Gram.Digits.digit q y j := by
  rw [← at_high,splice,Nat.add_mul_div_left _ _ (pow_pos p _),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pow_pos p _)),zero_add]

theorem digit_bias {q b : ℕ} (l : 1 < q) (p : b < q) {n i : ℕ} (h : i < n) :
    Gram.Digits.digit q (b*ones q n) i = b := by
  have E : b*ones q n = packNat q n (fun _ ↦ b) := by
    rw [ones_eq l]
    simp only [packNat,Finset.mul_sum,one_mul]
  rw [E,digit_packNat (by omega) (fun _ _ ↦ p) h]

variable {f : ℕ → ℤ} {s n m u w b : ℕ}

theorem Chunk.join (p : 0 < b) (h : Chunk b f s n u) (k : Chunk b f (s+n) m w) :
    Chunk b f s (n+m) (splice (2*b) n u w) := by
  intro i hi
  by_cases a : i < n
  · rw [low_splice _ _ _ a]
    exact h i a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
  rw [high_splice (by omega),← add_assoc]
  exact k j (by omega)

theorem Chunk.blank (p : 0 < b) (e : ∀ i < n, f (s+i) = 0) :
    Chunk b f s n (b * ones (2*b) n) := by
  intro i hi
  rw [digit_bias (by omega) (by omega) hi,e i hi,zero_add]

theorem minus_tail {r : ℤ} (v : Vertex r) :
    Chunk (2^30) (minusEntry r) 1178 1653 (2^30 * ones (2*2^30) 1653) :=
  Chunk.blank (by decide) (fun i h ↦ (void_both v (m := 1178+i) (by omega) (by omega)).1)

theorem plus_tail {r : ℤ} (v : Vertex r) :
    Chunk (2^30) (plusEntry r) 1178 1653 (2^30 * ones (2*2^30) 1653) :=
  Chunk.blank (by decide) (fun i h ↦ (void_both v (m := 1178+i) (by omega) (by omega)).2)

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.Chunk.join
#check @Cubic.minus_tail
#check @Cubic.plus_tail
#print axioms Cubic.Chunk.join
#print axioms Cubic.minus_tail
#print axioms Cubic.plus_tail
