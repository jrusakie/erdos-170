module

public import Ruler170.TreeCosStep

/-!
# A kernel-computable approximation to cosine on [0,64]

At u = P/(65536 Q), approximate 1 − cos(2u) by twice
the square of the cubic sine polynomial, then duplicate 15 times.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.CosInt

def seed (P R : ℕ) : ℕ := 2*S*P^2*(6*R^2-P^2)^2/(36*R^6)
def cosine (P Q : ℕ) : ℤ := (S:ℤ) - iterate 15 (seed P (65536*Q))
def tol : ℕ := 10^15

noncomputable section

private theorem cubic {u : ℝ} (p : 0 ≤ u) (q : u ≤ 0.001) :
    2*(u-u^3/6)^2 ≤ 2 ∧
    |2*(u-u^3/6)^2 - (1-cos (2*u))| ≤ 6/10^20 := by
  have b : |u-u^3/6| ≤ 0.0011 := by
    have r := pow_le_pow_left₀ p q 3
    have z := pow_nonneg p 3
    rw [abs_le]
    constructor <;> linarith only [p,q,r,z]
  have e : |sin u - (u-u^3/6)| ≤ 1/10^17 := by
    have h := sin_bound ((abs_of_nonneg p).trans_le (q.trans (by norm_num)))
    rw [abs_of_nonneg p] at h
    exact h.trans (by linarith only [pow_le_pow_left₀ p q 5])
  constructor
  · have h := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at h
    linarith only [h]
  have h : |(u-u^3/6)+sin u| ≤ 0.003 := by
    obtain ⟨b₁,b₂⟩ := abs_le.mp b
    obtain ⟨e₁,e₂⟩ := abs_le.mp e
    rw [abs_le]
    constructor <;> linarith only [b₁,b₂,e₁,e₂]
  rw [cos_two_mul_eq_one_sub,sub_sub_cancel,
    show 2*(u-u^3/6)^2 - 2*sin u^2 =
      2*((u-u^3/6)-sin u)*((u-u^3/6)+sin u) by ring,
    abs_mul,abs_mul,abs_sub_comm _ (sin u),abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left e (by norm_num)) h
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem seed_error {P R : ℕ} (hr : 0 < R) (h : 1000*P ≤ R) :
    seed P R ≤ 2*S ∧
    |val (seed P R) - (1-cos (2*((P:ℝ)/R)))| ≤ 1/10^19 := by
  have hs := pos
  have r : 0 < (R:ℝ) := by exact_mod_cast hr
  have q : (P:ℝ)/R ≤ 0.001 := by
    rw [div_le_iff₀ r]
    have : 1000*(P:ℝ) ≤ R := by exact_mod_cast h
    linarith
  have b : P^2 ≤ 6*R^2 :=
    (Nat.pow_le_pow_left (show P ≤ R by omega) 2).trans (by omega)
  have f := division (n := 2*S*P^2*(6*R^2-P^2)^2) (d := 36*R^6) (by positivity)
  have eq : ((2*S*P^2*(6*R^2-P^2)^2:ℕ):ℝ) / (((36*R^6:ℕ):ℝ)*S) =
      2*((P:ℝ)/R-((P:ℝ)/R)^3/6)^2 := by
    push_cast [Nat.cast_sub b]
    field_simp
    ring
  rw [eq] at f
  obtain ⟨lo,hi⟩ := cubic (by positivity) q
  constructor
  · have w : val (seed P R) ≤ 2 := f.1.trans lo
    exact_mod_cast (div_le_iff₀ hs).mp w
  unfold seed
  obtain ⟨u,v⟩ := abs_le.mp hi
  have cost : 1/(S:ℝ) + 6/10^20 ≤ 1/10^19 := by norm_num [S]
  rw [abs_le]
  constructor <;> linarith only [u,v,f.1,f.2,cost,show 0 ≤ 1/(S:ℝ) by positivity]

theorem cosine_error {P Q : ℕ} (hq : 0 < Q) (h : P ≤ 64*Q) :
    |(cosine P Q:ℝ) - (S:ℝ)*cos ((P:ℝ)/Q)| ≤ tol := by
  have r : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hs := pos
  obtain ⟨b,e⟩ := seed_error (P := P) (R := 65536*Q) (by positivity) (by omega)
  have w := (iterate_error b e 15).2
  rw [show (2:ℝ)^15*(2*((P:ℝ)/((65536*Q:ℕ):ℝ))) = (P:ℝ)/Q by
    push_cast; ring] at w
  have f := mul_le_mul_of_nonneg_left w hs.le
  unfold cosine
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    show (S:ℝ) - (iterate 15 (seed P (65536*Q)):ℝ) - S*cos ((P:ℝ)/Q) =
      -((S:ℝ) * (val (iterate 15 (seed P (65536*Q))) - (1-cos ((P:ℝ)/Q)))) by
        unfold val; field_simp; ring,
    abs_neg,abs_mul,abs_of_pos hs]
  exact f.trans (by norm_num [S,tol])

end
end Ruler170.Branches.Trees.CosInt

open Ruler170.Branches.Trees.CosInt
#check @cosine_error
#print axioms seed_error
#print axioms cosine_error
