module

public import Ruler170.IntegerGram

/-! # Entry bounds and the integer test used at all five matrices -/

@[expose] public section
noncomputable section

namespace Ruler170.Gram

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def residual (H L : ι → ι → ℤ) (i j : ι) : ℝ := ↑(H i j-product L i j)

structure Data (M : ι → ι → ℝ) (H L : ι → ι → ℤ) (b : ℝ) : Prop where
  symmetry : ∀ i j, M i j = M j i
  errors : ∀ i j, |2^60*M i j-H i j| ≤ b
  dominance : ∀ i, Fintype.card ι * b ≤ ∑ j, signed (residual H L) i j

def Test (M : ι → ι → ℝ) := ∃ H L b, Data M H L b

theorem positive {M : ι → ι → ℝ} (T : Test M) (x : ι → ℝ) : 0 ≤ value M x := by
  obtain ⟨H,L,b,h⟩ := T
  let A (i j : ι) := 2^60*M i j - (product L i j:ℝ)
  have s (i j : ι) : A i j = A j i := by
    have e : product L i j = product L j i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [A,e,h.symmetry i j]
  have z (i j : ι) : signed (residual H L) i j-b ≤ signed A i j := by
    have t : |A i j-residual H L i j| ≤ b := by
      simpa only [A,residual,Int.cast_sub,sub_sub_sub_cancel_right] using h.errors i j
    by_cases v : i=j
    · simp only [signed,ite_eq_left v]
      linarith only [(abs_le.mp t).1]
    simp only [signed,ite_eq_right v]
    linarith only [abs_sub_abs_le_abs_sub (A i j) (residual H L i j),t]
  have d (i : ι) : 0 ≤ ∑ j, signed A i j := by
    refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ z i j)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      sub_nonneg] using h.dominance i
  have E := dd A s d x
  have K : value A x = 2^60*value M x - value (fun i j ↦ (product L i j:ℝ)) x := by
    simp only [value,A,sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
  rw [K] at E
  linarith only [E,energy L x]

omit [Fintype ι] [DecidableEq ι] in
theorem rounding {u v x y a b : ℝ} (p : |u-x| ≤ 0.51) (q : |v-y| ≤ 0.51)
    (s : |x| ≤ a) (t : |y| ≤ b) :
    |u*v-x*y| ≤ 0.51*(a+b)+1 := by
  rw [show u*v-x*y = (u-x)*(v-y)+(u-x)*y+x*(v-y) by ring]
  refine (abs_add_le ..).trans ?_
  refine (add_le_add_left (abs_add_le ..) _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have P := mul_le_mul p q (abs_nonneg _) (by norm_num)
  have Q := mul_le_mul p t (abs_nonneg _) (by norm_num)
  have R := mul_le_mul s q (abs_nonneg _) ((abs_nonneg _).trans s)
  linarith only [P,Q,R]

end Ruler170.Gram
#print axioms Ruler170.Gram.positive
