module

public import Ruler170.GramCheck

/-! # The constant-cell projection and the two Schur comparisons -/

@[expose] public section
noncomputable section

namespace Ruler170.Gram

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def unit (i j : ι) : ℝ := if i=j then 1 else 0
def combine (M D : ι → ι → ℝ) (b c : ℝ) (i j : ι) := M i j - b*unit i j - c*D i j

theorem unit_value (x : ι → ℝ) : value unit x = norm2 x := by
  simp [unit,value,norm2,pow_two]

theorem combine_value (M D : ι → ι → ℝ) (b c : ℝ) (x : ι → ℝ) :
    value (combine M D b c) x = value M x - b*norm2 x - c*value D x := by
  rw [← unit_value x]
  simp only [value,combine,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

omit [DecidableEq ι] in
theorem norm2_nonneg (x : ι → ℝ) : 0 ≤ norm2 x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

def margin : ℝ := 0.00594
def edge : ℝ := 0.00243+0.00120
def schur (M D : ι → ι → ℝ) (a g : ℝ) :=
  combine M D (margin+5*edge^2/(4*g)) (5*a^2/g)
def coupling (D : ι → ι → ℝ) (a : ℝ) (x : ι → ℝ) :=
  5*a^2*value D x + (5/4)*edge^2*norm2 x

theorem discrete {M D : ι → ι → ℝ} {a g : ℝ}
    (h : Test (schur M D a g)) (p : 0 < g) (x : ι → ℝ) :
    coupling D a x ≤ g*(value M x - margin*norm2 x) := by
  have E := positive h x
  rw [schur,combine_value] at E
  field_simp at E
  unfold coupling
  linarith only [E]

omit [DecidableEq ι] in
theorem mixed {D : ι → ι → ℝ} {a b d : ℝ} {x : ι → ℝ}
    (l : b^2 ≤ a^2*value D x) (h : d^2 ≤ edge^2*norm2 x) :
    (b+d)^2 ≤ coupling D a x := by
  unfold coupling
  linarith only [l,h,sq_nonneg (4*b-d)]

theorem compressed {M D : ι → ι → ℝ} {a g w z f T : ℝ} {x : ι → ℝ}
    (mat : Test (schur M D a g)) (p : 0 < g) (n : 0 ≤ w) (m : 0 ≤ coupling D a x)
    (cross : z^2 ≤ w*coupling D a x) (high : (g+margin)*w ≤ f)
    (err : value M x+2*z+f-1e-10*(norm2 x+w) ≤ T) :
    0.00593*(norm2 x+w) ≤ T := by
  have R := discrete mat p x
  have H := nonneg_of_mul_nonneg_right (m.trans R) p
  have K : 0 ≤ value M x-margin*norm2 x + g*w + 2*z := by
    have L := cross.trans (mul_le_mul_of_nonneg_left R n)
    by_contra! h
    have F := add_nonneg H (mul_nonneg p.le n)
    have G := pow_lt_pow_left₀ (show value M x-margin*norm2 x + g*w < -(2*z) by
      linarith only [h]) F (by decide : (2:ℕ) ≠ 0)
    linarith only [G,L,sq_nonneg (value M x-margin*norm2 x-g*w)]
  unfold margin at K high
  linarith only [K,high,err,n,norm2_nonneg x]

def pairCheck (E : ι → ι → ℝ) (i j : ι) := 0.150897*unit i j - E i j

theorem pair {E : ι → ι → ℝ} {w z f T : ℝ} {x : ι → ℝ}
    (mat : Test (pairCheck E)) (n : 0 ≤ w)
    (cross : z^2 ≤ 0.00043^2 * norm2 x*w) (high : f ≤ 0.00043*w)
    (err : T ≤ value E x+2*z+f+1e-10*(norm2 x+w)) :
    T ≤ 0.150900*(norm2 x+w) := by
  have R := positive mat x
  have K : value (pairCheck E) x = 0.150897*norm2 x-value E x := by
    rw [← unit_value x]
    simp only [value,pairCheck,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [K] at R
  have L : 2*z ≤ 0.000002*norm2 x+0.15*w := by
    by_contra! h
    have V := norm2_nonneg x
    have G := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [G,cross,sq_nonneg (0.000002*norm2 x-0.15*w),mul_nonneg V n]
  linarith only [R,L,high,err,n,norm2_nonneg x]

end Ruler170.Gram
#print axioms Ruler170.Gram.compressed
#print axioms Ruler170.Gram.pair
