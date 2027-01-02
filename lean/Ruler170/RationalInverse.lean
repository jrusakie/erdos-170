module

public import Ruler170.Selection
public import Ruler170.Trisection
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# An explicit finite formula for the bordered inverse

All entries used by this formula are rational for rational piecewise
polynomial input and a rational boundary. The proof of the bit-size bound
is separate. No integral equation solver occurs in the definition.
-/

@[expose] public section
open Matrix MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

namespace Cells

variable {ι : Type} [Fintype ι] {s l a w Q : ℝ} (P : Cells s l ι)
    {f u : ℝ → ℝ} {M : Matrix ι ι ℝ}

theorem plus (hf : Piece s f) (hu : Piece s u) (x : ℝ) (t : ℝ) (ht : t ∈ Icc s 1) :
    P.model a M (f+x • u) t = P.model a M f t + x * P.model a M u t := by
  have av : P.avg (f+x • u) = P.avg f + x • P.avg u := by
    funext j
    simp only [avg,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [integral_add hf.integrable.integrableOn (hu.integrable.integrableOn.const_mul x),
      integral_const_mul]
    ring
  rw [P.at_point ht,P.at_point ht,P.at_point ht,av,mulVec_add,mulVec_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [DecidableEq ι]

def invert (a : ℝ) (M : Matrix ι ι ℝ) (F : ℝ → ℝ) : ℝ → ℝ :=
  let v := (shifted a M)⁻¹ *ᵥ P.avg F
  a⁻¹ • (cut s F - P.step (M *ᵥ v))

theorem invert_spec (test : Rows a w Q M) {E : ℝ} {F : ℝ → ℝ}
    (hF : Measurable F) (e : 0 ≤ E) (h : ∀ t ∈ Icc s 1, |F t| ≤ E) :
    Piece s (P.invert a M F) ∧ (∀ t ∈ Icc s 1, P.model a M (P.invert a M F) t = F t) ∧
    ∀ t, |P.invert a M F t| ≤ Q*E := by
  have hu : Piece s (cut s F) := by
    refine ⟨hF.indicator measurableSet_Icc,⟨E,fun t ↦ ?_⟩,
      fun t ht ↦ by rw [cut,indicator_of_notMem ht]⟩
    by_cases ht : t ∈ Icc s 1
    · rw [cut,indicator_of_mem ht]; exact h t ht
    · rw [cut,indicator_of_notMem ht,abs_zero]; exact e
  have ns : IsUnit (shifted a M).det :=
    (isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp test.solve)
  let x := (shifted a M)⁻¹ *ᵥ P.avg F
  have hx : shifted a M *ᵥ x = P.avg F := by
    rw [show x = _ from rfl, mulVec_mulVec,mul_nonsing_inv _ ns,one_mulVec]
  let v := M *ᵥ x
  let g := P.invert a M F
  have hg : Piece s g := (hu.sub (P.bStep v)).smul _
  have hn : a ≠ 0 := by linarith only [test.alpha]
  have eq (t : ℝ) (ht : t ∈ Icc s 1) : F t = a*g t + v (P.index t) := by
    change F t = a*(a⁻¹ • (cut s F - P.step v)) t + v (P.index t)
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,P.on_step v ht,cut,indicator_of_mem ht]
    field_simp
    ring
  have av : P.avg g = x := by
    ext i
    have H := congrFun hx i
    rw [shifted_value,P.affine hg v eq i] at H
    exact mul_left_cancel₀ hn (add_right_cancel H.symm)
  have out (t : ℝ) (ht : t ∈ Icc s 1) : P.model a M g t = F t := by
    rw [P.at_point ht,av]
    exact (eq _ ht).symm
  exact ⟨hg,out,(P.resolvent test).norm _ hg _ e fun _ ht ↦ by rw [out _ ht]; exact h _ ht⟩

end Cells

namespace Series

abbrev Pair := ℝ × (ℝ → ℝ)
abbrev InBox (s : ℝ) (X : Pair) (r : ℝ) := Box s r X.1 X.2

structure Input (s : ℝ) (X : Pair) (r : ℝ) : Prop where
  meas : Measurable X.2
  val : |X.1| ≤ r
  bound : ∀ t ∈ Icc s 1, |X.2 t| ≤ r

variable {s : ℝ}

def solve (hs : s ∈ axis) (h : ℝ → ℝ) (Y : Pair) : Pair :=
  let inv := (Mesh.grid hs).invert a₀ (Mesh.mat .primal h)
  let p := inv (fun t ↦ -padded s h 0 t)
  let u := inv Y.2
  let x := (Y.1 - u s)/p s
  (x,u+x • p)

def D (hs : s ∈ axis) (h : ℝ → ℝ) (X : Pair) (t : ℝ) : ℝ :=
  (Mesh.grid hs).model a₀ (Mesh.mat .primal h) X.2 t + X.1 * padded s h 0 t

/-- Two further tests on one millionth of the interval. -/
structure Narrow (h v p : ℝ → ℝ) : Prop extends Tables h v p where
  tip : ∀ t ∈ Icc b₀ (b₀+0.000001), |h t| ≤ 0.000004
  before : ∀ t ∈ Ico (b₀-0.000001) b₀, |phi h t-1| ≤ 0.000002

end Series
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Cells.invert_spec
