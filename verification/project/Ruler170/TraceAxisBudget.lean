module

public import Ruler170.TraceAxisStep
public import Ruler170.TraceExactSource
public import Ruler170.JetBudget

/-! Los factores de rango se incorporan a las filas sin coste de redondeo. -/

@[expose] public section
open Real MeasureTheory Set Finset
noncomputable section

namespace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel Ruler170.Shares
open Ruler170.Gram.Digits Ruler170.Stationary

def word (z : ℕ) : SignedWord :=
  ⟨packNat rowBase 1416 (component z),2^26 * ones rowBase 1416⟩

theorem word_read (z : ℕ) (i : Cell) : (word z).entry rowBase i.val = signed z i := by
  have E : 2^26 * ones rowBase 1416 = packNat rowBase 1416 (fun _ ↦ 2^26) := by
    rw [ones_eq rowBase_large]
    simp only [packNat,mul_sum,one_mul]
  have C : 2^27 ≤ rowBase := le_trans (by decide) rowBase_floor
  have F : ∀ j < 1416, component z j < rowBase :=
    fun _ _ ↦ lt_of_lt_of_le (Nat.mod_lt _ (by decide)) C
  have G : ∀ _j : ℕ, _j < 1416 → (2:ℕ)^26 < rowBase :=
    fun _ _ ↦ lt_of_lt_of_le (by decide) C
  simp only [word,SignedWord.entry,E,digit_packNat (by omega) F i.isLt,
    digit_packNat (by omega) G i.isLt,signed,Nat.cast_pow,Nat.cast_ofNat]

def budget : ProfileBudget :=
  ⟨⟨500000000,2^69⟩,⟨0.51,2^27⟩,⟨0.51,2^30⟩,⟨0.51,2^30⟩,
   ⟨0.51,2^30⟩,⟨0.51,2^30⟩,⟨0,2^26⟩,⟨0,2^26⟩⟩

theorem budget_error : budget.total.error = 2827335404.3003 := by
  norm_num [budget,ProfileBudget.total,Allowance.plus,Allowance.times]

theorem budget_fits : budget.Fits := by
  norm_num [ProfileBudget.Fits,budget,ProfileBudget.total,Allowance.plus,Allowance.times]

structure Six where
  tau : SignedWord
  xi : SignedWord
  zMinus : SignedWord
  zPlus : SignedWord
  theta : SignedWord
  eta : SignedWord

def Six.full (d : Six) : UpperTables :=
  ⟨d.tau,d.xi,d.zMinus,d.zPlus,d.theta,d.eta,word X,word W⟩

def plan (Z : Test) := referencePlan chosen Z

structure Six.ValidFor (d : Six) (Z : Test) (r : ℝ) : Prop where
  tau : ∀ i : Cell, budget.tau.At 60 (profileTau 0.6219 i) (d.tau.entry rowBase i.val)
  theta : ∀ i : Cell, budget.theta.At 26 (rowTheta i) (d.theta.entry rowBase i.val)
  xi : ∀ i : Cell, budget.xi.At 34 ((plan Z).xi r i) (d.xi.entry rowBase i.val)
  zMinus : ∀ m < 2831, budget.zMinus.At 34 ((plan Z).zMinus r m) (d.zMinus.entry rowBase m)
  eta : ∀ i : Cell, budget.eta.At 24 (rowEta i) (d.eta.entry rowBase i.val)
  zPlus : ∀ m < 2831, budget.zPlus.At 36 ((plan Z).zPlus r m) (d.zPlus.entry rowBase m)

variable {Z : Test} {r : ℝ} {d : Six}

theorem Six.ValidFor.all (e : d.ValidFor Z r) :
    Budgeted budget (plan Z) 0.6219 r d.full := by
  refine ⟨e.tau,e.theta,e.xi,e.zMinus,e.eta,e.zPlus,?_,?_⟩
  · intro i
    change EntryApprox (2^30 * coeff chosen.u i) ((word X).entry rowBase i.val) 0 (2^26)
    rw [word_read,chosen,orthogonal_pair.exact_u]
    exact ⟨by rw [sub_self,abs_zero],signed_range X i⟩
  intro i
  change EntryApprox (2^30 * (coeff chosen.v i / 2)) ((word W).entry rowBase i.val) 0 (2^26)
  rw [word_read,chosen,orthogonal_pair.exact_w]
  exact ⟨by rw [sub_self,abs_zero],signed_range W i⟩

theorem Six.ValidFor.entry (e : d.ValidFor Z r) (i j : Cell) (h : i ≤ j) :
    |2^60*(plan Z).sign 0.6219 r i j-d.full.matrix i j| ≤ ((2827335405 : ℤ) : ℝ) :=
  (e.all.entry h).error.trans (by rw [budget_error]; norm_num)

/-- La diagonal se contrasta con el presupuesto reducido, sin modificar
    la cota de los coeficientes del factor ni el signo que hay que probar. -/
theorem Six.ValidFor.upper {U : ℕ → ℕ → ℕ} {c t : ℕ} (e : d.ValidFor Z r)
    (cap : c ≤ 2^32) (bits : (2:ℤ)^t ≤ 2*(c : ℤ))
    (size : ∀ v < 1416, ∀ k < 1416, U v k < 2^29)
    (rows : ∀ i : Cell, ∃ K : ℕ,
      let n := 1416-i.val
      let P := (d.full.code i).pos + rowPlus n c (sumsRow U K i)
      let D := (d.full.code i).neg + rowMinus n K (dotRow U K i)
      let R := remainder rowBase n P D
      8*K ≤ 1416 ∧ (∀ k : Cell, 8*K ≤ k.val → factor U i k = 0) ∧
      1416*(2827335405 : ℤ) + 1416*(c : ℤ) ≤ ((R % rowBase : ℕ) : ℤ) ∧
      2 * (R % rowBase) < rowBase ∧
      (R / rowBase &&& mask rowBase (n-1) t) = R / rowBase) :
    UpperTest ((plan Z).sign 0.6219 r) :=
  UpperTest.of_tables (T := d.full) (b := 2827335405) cap bits
    (e.all.hH budget_fits) size e.entry rows

theorem geometry {J : (plan Z).JetData} (h : J.Bounds)
    (tests : ∀ r ∈ Second, UpperTest ((plan Z).sign 0.6219 r)) :
    (plan Z).LowGeometry :=
  Plan.JetData.geometry h directions
    (fun r hr ↦ (tests r hr).sign ((plan Z).sign_symm _ _))

end Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Wirtinger.Trace.IntegerAxes
#check @Six.ValidFor.upper
#check @geometry
#print axioms word_read
#print axioms Six.ValidFor.all
#print axioms Six.ValidFor.upper
#print axioms geometry
