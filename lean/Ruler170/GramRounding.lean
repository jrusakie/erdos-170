module

public import Ruler170.GramProfiles

/-!
# From one-dimensional profile bounds to upper Gram rows

Each of the five products has total binary exponent 60. The two
antidiagonal tables use 2831 entries. All rounding assumptions are
on individual signed digits, before any row is formed.
-/

@[expose] public section
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

structure EntryApprox (u : ℝ) (x : ℤ) (e : ℝ) (b : ℤ) : Prop where
  error : |u - (x : ℝ)| ≤ e
  bound : |x| ≤ b

namespace EntryApprox
variable {u v e f : ℝ} {x y b c : ℤ}

theorem add (h : EntryApprox u x e b) (k : EntryApprox v y f c) :
    EntryApprox (u+v) (x+y) (e+f) (b+c) := by
  constructor
  · rw [Int.cast_add,add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add h.error k.error)
  · exact (abs_add_le ..).trans (add_le_add h.bound k.bound)

theorem sub (h : EntryApprox u x e b) (k : EntryApprox v y f c) :
    EntryApprox (u-v) (x-y) (e+f) (b+c) := by
  constructor
  · rw [Int.cast_sub,show u-v-((x:ℝ)-y) = (u-x)-(v-y) by ring]
    exact (abs_sub ..).trans (add_le_add h.error k.error)
  · exact (abs_sub ..).trans (add_le_add h.bound k.bound)

end EntryApprox

def ScaledEntry (p q : ℕ) (u : ℝ) (x : ℤ) : Prop :=
  EntryApprox (2^p*u) x 0.51 (2^q)

theorem ScaledEntry.product {u v : ℝ} {x y : ℤ} {p q l m : ℕ}
    (h : ScaledEntry p q u x) (k : ScaledEntry l m v y) (scale : p+l=60) :
    EntryApprox (2^60*(u*v)) (x*y) (0.51*((2:ℝ)^q+2^m)+1) ((2:ℤ)^q * 2^m) := by
  unfold ScaledEntry at h k
  constructor
  · rw [← scale,pow_add,mul_mul_mul_comm,Int.cast_mul]
    exact Gram.rounding h.error k.error (by exact_mod_cast h.bound) (by exact_mod_cast k.bound)
  · rw [abs_mul]
    exact mul_le_mul h.bound k.bound (abs_nonneg _) (by positivity)

structure ProfileRounding (A : Plan) (a r : ℝ) (T : UpperTables) : Prop where
  tau : ∀ d : Cell, ScaledEntry 60 69 (profileTau a d) (T.tau.entry rowBase d.val)
  theta : ∀ i : Cell, ScaledEntry 26 27 (rowTheta i) (T.theta.entry rowBase i.val)
  xi : ∀ d : Cell, ScaledEntry 34 30 (A.xi r d) (T.xi.entry rowBase d.val)
  zMinus : ∀ m < 2831, ScaledEntry 34 30 (A.zMinus r m) (T.zMinus.entry rowBase m)
  eta : ∀ i : Cell, ScaledEntry 24 30 (rowEta i) (T.eta.entry rowBase i.val)
  zPlus : ∀ m < 2831, ScaledEntry 36 30 (A.zPlus r m) (T.zPlus.entry rowBase m)
  u : ∀ i : Cell, ScaledEntry 30 30 (A.profileU i) (T.u.entry rowBase i.val)
  w : ∀ i : Cell, ScaledEntry 30 30 (A.profileW i) (T.w.entry rowBase i.val)

namespace ProfileRounding
variable {A : Plan} {a r : ℝ} {T : UpperTables}

theorem entry (h : ProfileRounding A a r T) {i j : Cell} (ij : i ≤ j) :
    EntryApprox (2^60 * A.sign a r i j) (T.matrix i j) 4517768729.99 (2^70) := by
  have t := h.tau (lagCell i j)
  unfold ScaledEntry at t
  have d₁ := (h.theta i).product (h.xi (lagCell i j)) (by decide)
  have d₂ := (h.theta i).product (h.zMinus _ (antiIndex_lt ij)) (by decide)
  have d₃ := (h.eta i).product (h.zPlus _ (antiIndex_lt ij)) (by decide)
  have d₄ := (h.u i).product (h.u j) (by decide)
  have d₅ := (h.w i).product (h.w j) (by decide)
  have total := (((t.add (d₁.add d₂)).add d₃).sub d₄).sub d₅
  rw [A.sign_profiles a r ij, matrix_profiles T ij]
  simp only [mul_add,mul_sub]
  exact ⟨le_trans total.error (by norm_num),le_trans total.bound (by norm_num)⟩

theorem hH (h : ProfileRounding A a r T) (i j : Cell) (ij : i ≤ j) :
    |T.matrix i j| ≤ 2^70 :=
  (h.entry ij).bound

theorem e (h : ProfileRounding A a r T) (i j : Cell) (ij : i ≤ j) :
    |2^60*A.sign a r i j - (T.matrix i j : ℝ)| ≤ ((4600000000 : ℤ) : ℝ) :=
  le_trans (h.entry ij).error (by norm_num)

end ProfileRounding

theorem UpperTest.of_profiles {A : Plan} {a r : ℝ} {T : UpperTables} {U : ℕ → ℕ → ℕ}
    {c t : ℕ} (round : ProfileRounding A a r T)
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
  UpperTest.of_tables (b := 4600000000) cap budget round.hH size round.e rows

end Ruler170.Wirtinger.Trace

#check @Ruler170.Wirtinger.Trace.ProfileRounding.mk
#check @Ruler170.Wirtinger.Trace.ProfileRounding.entry
#check @Ruler170.Wirtinger.Trace.ProfileRounding.hH
#check @Ruler170.Wirtinger.Trace.ProfileRounding.e
#check @Ruler170.Wirtinger.Trace.UpperTest.of_profiles
#print axioms Ruler170.Wirtinger.Trace.ScaledEntry.product
#print axioms Ruler170.Wirtinger.Trace.ProfileRounding.entry
#print axioms Ruler170.Wirtinger.Trace.ProfileRounding.hH
#print axioms Ruler170.Wirtinger.Trace.ProfileRounding.e
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_profiles
