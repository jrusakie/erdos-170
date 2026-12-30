module

public import Ruler170.LowGeometry

/-!
# A Gram certificate from the upper triangle

The uniform residual criterion of report 2-2 needs only the indicated
triangle of H. Complete H symmetrically and keep all rows of L unchanged.
No encoding of either matrix is assumed here.
-/

@[expose] public section
noncomputable section

namespace Ruler170.Gram

variable {ι : Type} [LinearOrder ι]

def upperCompletion (H : ι → ι → ℤ) (i j : ι) : ℤ := H (min i j) (max i j)

theorem upperCompletion_eq (H : ι → ι → ℤ) {i j : ι} (h : i ≤ j) :
    upperCompletion H i j = H i j := by
  rw [upperCompletion,min_eq_left h,max_eq_right h]

theorem upperCompletion_symm (H : ι → ι → ℤ) (i j : ι) :
    upperCompletion H i j = upperCompletion H j i := by
  rw [upperCompletion,upperCompletion,min_comm i j,max_comm i j]

variable [Fintype ι]

theorem upper_residual_symm (H L : ι → ι → ℤ) (i j : ι) :
    residual (upperCompletion H) L i j = residual (upperCompletion H) L j i := by
  have p : product L i j = product L j i :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [residual,residual,upperCompletion_symm H i j,p]

/-- A common off-diagonal bound costs exactly one copy per other index. -/
theorem signed_sum {A : ι → ι → ℝ} {b c : ℝ} (i : ι)
    (o : ∀ j, i ≠ j → |A i j| ≤ c)
    (d : Fintype.card ι * b + ((Fintype.card ι : ℝ) - 1) * c ≤ A i i) :
    Fintype.card ι * b ≤ ∑ j, signed A i j := by
  let n : ℝ := Fintype.card ι
  calc
    _ = ∑ j : ι, ((if i = j then n*b+n*c else 0) - c) := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp [n]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases h : i = j
      · subst j
        simp only [signed,ite_true,n]
        linarith only [d]
      rw [signed,ite_eq_right h,ite_eq_right h,zero_sub]
      exact neg_le_neg (o j h)

theorem data_of_upper {M : ι → ι → ℝ} {H L : ι → ι → ℤ} {b c : ℝ}
    (m : ∀ i j, M i j = M j i)
    (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ b)
    (o : ∀ i j, i < j → |residual H L i j| ≤ c)
    (d : ∀ i, Fintype.card ι * b + ((Fintype.card ι : ℝ) - 1) * c ≤ residual H L i i) :
    Data M (upperCompletion H) L b := by
  refine ⟨m,?_,?_⟩
  · intro i j
    rcases le_total i j with ij|ji
    · rw [upperCompletion_eq H ij]
      exact e i j ij
    rw [m i j,upperCompletion_symm H i j,upperCompletion_eq H ji]
    exact e j i ji
  intro i
  have above (x y : ι) (h : x < y) : |residual (upperCompletion H) L x y| ≤ c := by
    simpa only [residual,upperCompletion_eq H h.le] using o x y h
  apply signed_sum (c := c)
  · intro j ne
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact above i j ij
    rw [upper_residual_symm H L i j]
    exact above j i ji
  simpa only [residual,upperCompletion_eq H (le_refl i)] using d i

end Ruler170.Gram

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral

theorem Sign.of_upper {M : Form} {H L : Cell → Cell → ℤ} {b c : ℝ}
    (m : ∀ i j, M i j = M j i)
    (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ b)
    (o : ∀ i j, i < j → |Gram.residual H L i j| ≤ c)
    (d : ∀ i, 1416*b + 1415*c ≤ Gram.residual H L i i) : Sign M := by
  have g := Gram.data_of_upper m e o (by
    intro i
    simpa [Cell,show (1416:ℝ) - 1 = 1415 by norm_num] using d i)
  exact ⟨Gram.upperCompletion H,L,b,g.errors,by simpa [Cell] using g.dominance⟩

def UpperTest (M : Form) : Prop :=
  ∃ (H L : Cell → Cell → ℤ) (b c : ℝ),
    (∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ b) ∧
    (∀ i j, i < j → |Gram.residual H L i j| ≤ c) ∧
    ∀ i, 1416*b + 1415*c ≤ Gram.residual H L i i

/-- Only the entry error needs a comparison with the real matrix. -/
theorem UpperTest.of_int {M : Form} {H L : Cell → Cell → ℤ} {b c : ℤ}
    (e : ∀ i j, i ≤ j → |2^60*M i j-H i j| ≤ (b : ℝ))
    (o : ∀ i j, i < j → |H i j-Gram.product L i j| ≤ c)
    (d : ∀ i, 1416*b + 1415*c ≤ H i i-Gram.product L i i) : UpperTest M := by
  refine ⟨H,L,b,c,e,?_,?_⟩
  · intro i j h
    unfold Gram.residual
    exact_mod_cast o i j h
  intro i
  unfold Gram.residual
  exact_mod_cast d i

theorem UpperTest.sign {M : Form} (t : UpperTest M) (m : ∀ i j, M i j = M j i) :
    Sign M := by
  obtain ⟨H,L,b,c,e,o,d⟩ := t
  exact Sign.of_upper m e o d

theorem Plan.low_geometry_of_upper (P : Plan) (dirs : Forms.small P.axes)
    (left : ∃ d : Jet (P.kernel 0.6219 (-0.0048)), d.Fits 0.00243)
    (right : ∃ d : Jet (P.kernel 0.6219 0.0071), d.Fits 0.00243)
    (neg : UpperTest (P.sign 0.6219 (-0.0048)))
    (pos : UpperTest (P.sign 0.6219 0.0071)) : P.LowGeometry := by
  refine ⟨dirs,?_,?_⟩
  · intro r hr
    rcases (show r = -0.0048 ∨ r = 0.0071 from hr) with rfl|rfl
    · exact left
    exact right
  intro r hr
  apply UpperTest.sign _ (P.sign_symm 0.6219 r)
  rcases (show r = -0.0048 ∨ r = 0.0071 from hr) with rfl|rfl
  · exact neg
  exact pos

end Ruler170.Wirtinger.Trace

#check @Ruler170.Gram.signed_sum
#check @Ruler170.Gram.data_of_upper
#check @Ruler170.Wirtinger.Trace.Sign.of_upper
#print Ruler170.Wirtinger.Trace.UpperTest
#check @Ruler170.Wirtinger.Trace.UpperTest.of_int
#check @Ruler170.Wirtinger.Trace.Plan.low_geometry_of_upper
#print axioms Ruler170.Gram.upper_residual_symm
#print axioms Ruler170.Gram.signed_sum
#print axioms Ruler170.Gram.data_of_upper
#print axioms Ruler170.Wirtinger.Trace.Sign.of_upper
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_int
#print axioms Ruler170.Wirtinger.Trace.UpperTest.sign
#print axioms Ruler170.Wirtinger.Trace.Plan.low_geometry_of_upper
