module

public import Ruler170.GramRounding

/-! Error y tamaño de los perfiles con tolerancias independientes. -/

@[expose] public section
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

structure Allowance where
  error : ℝ
  size : ℤ

namespace Allowance

def plus (x y : Allowance) : Allowance := ⟨x.error+y.error,x.size+y.size⟩

def times (x y : Allowance) : Allowance :=
  ⟨x.error*y.error + x.error*y.size + x.size*y.error, x.size*y.size⟩

def At (x : Allowance) (p : ℕ) (u : ℝ) (i : ℤ) := EntryApprox (2^p*u) i x.error x.size

theorem At.product {x y : Allowance} {u v : ℝ} {i j : ℤ} {p q : ℕ}
    (h : x.At p u i) (k : y.At q v j) (scale : p+q=60) : (x.times y).At 60 (u*v) (i*j) := by
  unfold At at h k ⊢
  constructor
  · rw [← scale,pow_add,mul_mul_mul_comm,Int.cast_mul]
    have hi : |(i:ℝ)| ≤ x.size := by exact_mod_cast h.bound
    have hj : |(j:ℝ)| ≤ y.size := by exact_mod_cast k.bound
    have e := (abs_nonneg _).trans h.error
    rw [show 2^p*u*(2^q*v)-(i:ℝ)*j =
      (2^p*u-i)*(2^q*v-j)+(2^p*u-i)*j+i*(2^q*v-j) by ring]
    refine (abs_add_le ..).trans ?_
    refine (add_le_add_left (abs_add_le ..) _).trans ?_
    rw [abs_mul,abs_mul,abs_mul]
    exact add_le_add (add_le_add (mul_le_mul h.error k.error (abs_nonneg _) e)
      (mul_le_mul h.error hj (abs_nonneg _) e))
      (mul_le_mul hi k.error (abs_nonneg _) ((abs_nonneg _).trans hi))
  rw [abs_mul]
  exact mul_le_mul h.bound k.bound (abs_nonneg _) ((abs_nonneg _).trans h.bound)

end Allowance

structure ProfileBudget where
  tau : Allowance
  theta : Allowance
  xi : Allowance
  zMinus : Allowance
  eta : Allowance
  zPlus : Allowance
  u : Allowance
  w : Allowance

def ProfileBudget.total (b : ProfileBudget) : Allowance :=
  (((b.tau.plus ((b.theta.times b.xi).plus (b.theta.times b.zMinus))).plus
    (b.eta.times b.zPlus)).plus (b.u.times b.u)).plus (b.w.times b.w)

def ProfileBudget.Fits (b : ProfileBudget) : Prop :=
  b.total.error ≤ 4600000000 ∧ b.total.size ≤ 2^70

structure Budgeted (b : ProfileBudget) (A : Plan) (a r : ℝ) (T : UpperTables) : Prop where
  tau : ∀ d : Cell, b.tau.At 60 (profileTau a d) (T.tau.entry rowBase d.val)
  theta : ∀ i : Cell, b.theta.At 26 (rowTheta i) (T.theta.entry rowBase i.val)
  xi : ∀ d : Cell, b.xi.At 34 (A.xi r d) (T.xi.entry rowBase d.val)
  zMinus : ∀ m < 2831, b.zMinus.At 34 (A.zMinus r m) (T.zMinus.entry rowBase m)
  eta : ∀ i : Cell, b.eta.At 24 (rowEta i) (T.eta.entry rowBase i.val)
  zPlus : ∀ m < 2831, b.zPlus.At 36 (A.zPlus r m) (T.zPlus.entry rowBase m)
  u : ∀ i : Cell, b.u.At 30 (A.profileU i) (T.u.entry rowBase i.val)
  w : ∀ i : Cell, b.w.At 30 (A.profileW i) (T.w.entry rowBase i.val)

namespace Budgeted
variable {b : ProfileBudget} {A : Plan} {a r : ℝ} {T : UpperTables}

theorem entry (h : Budgeted b A a r T) {i j : Cell} (ij : i ≤ j) :
    EntryApprox (2^60 * A.sign a r i j) (T.matrix i j) b.total.error b.total.size := by
  have t := h.tau (lagCell i j)
  have d₁ := (h.theta i).product (h.xi (lagCell i j)) (by decide)
  have d₂ := (h.theta i).product (h.zMinus _ (antiIndex_lt ij)) (by decide)
  have d₃ := (h.eta i).product (h.zPlus _ (antiIndex_lt ij)) (by decide)
  have d₄ := (h.u i).product (h.u j) (by decide)
  have d₅ := (h.w i).product (h.w j) (by decide)
  unfold Allowance.At at t d₁ d₂ d₃ d₄ d₅
  have total := (((t.add (d₁.add d₂)).add d₃).sub d₄).sub d₅
  rw [A.sign_profiles a r ij, matrix_profiles T ij]
  simp only [mul_add,mul_sub]
  exact total

theorem hH (h : Budgeted b A a r T) (f : b.Fits) (i j : Cell) (ij : i ≤ j) :
    |T.matrix i j| ≤ 2^70 :=
  (h.entry ij).bound.trans f.2

theorem e (h : Budgeted b A a r T) (f : b.Fits) (i j : Cell) (ij : i ≤ j) :
    |2^60*A.sign a r i j - (T.matrix i j : ℝ)| ≤ ((4600000000 : ℤ) : ℝ) :=
  (h.entry ij).error.trans (f.1.trans (by norm_num))

end Budgeted

theorem UpperTest.of_budget {b : ProfileBudget} {A : Plan} {a r : ℝ} {T : UpperTables} {U : ℕ → ℕ → ℕ}
    {c t : ℕ} (round : Budgeted b A a r T) (f : b.Fits)
    (cap : c ≤ 2^32) (budget : (2:ℤ)^t ≤ 2*(c : ℤ))
    (size : ∀ v < 1416, ∀ k < 1416, U v k < 2^29)
    (rows : ∀ i : Cell, ∃ K : ℕ,
      let n := 1416-i.val
      let P := (T.code i).pos + rowPlus n c (sumsRow U K i)
      let D := (T.code i).neg + rowMinus n K (dotRow U K i)
      let X := remainder rowBase n P D
      8*K ≤ 1416 ∧ (∀ k : Cell, 8*K ≤ k.val → factor U i k = 0) ∧
      1416*(4600000000 : ℤ) + 1416*(c : ℤ) ≤ ((X % rowBase : ℕ) : ℤ) ∧
      2 * (X % rowBase) < rowBase ∧
      (X / rowBase &&& mask rowBase (n-1) t) = X / rowBase) :
    UpperTest (A.sign a r) :=
  UpperTest.of_tables (b := 4600000000) cap budget (round.hH f) size (round.e f) rows

end Ruler170.Wirtinger.Trace

open Ruler170.Wirtinger.Trace
#check @Budgeted.mk
#check @UpperTest.of_budget
#print axioms Allowance.At.product
#print axioms Budgeted.entry
#print axioms UpperTest.of_budget
