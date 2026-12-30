module

public import Ruler170.GramModel

/-!
# Signed windows for the integer upper triangle

Use the offsets in the one-variable formula of report 2-2.
Read the two components of a table separately before taking linear
combinations. The components of the resulting row may carry freely.
-/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits

def windowNat (B X s n : ℕ) : ℕ := X / B^s % B^n

theorem windowNat_eq (B X s n : ℕ) :
    windowNat B X s n = packNat B n (fun d ↦ digit B X (s+d)) := by
  have shift : digit B (X / B^s) = fun d ↦ digit B X (s+d) := by
    funext d
    rw [digit,digit,Nat.div_div_eq_div_mul,pow_add]
  rw [windowNat,← recover,shift]

structure SignedWord where
  pos : ℕ
  neg : ℕ

namespace SignedWord

def val (x : SignedWord) : ℤ := (x.pos : ℤ) - (x.neg : ℤ)

def entry (x : SignedWord) (B j : ℕ) : ℤ :=
  (digit B x.pos j : ℤ) - (digit B x.neg j : ℤ)

def window (x : SignedWord) (B s n : ℕ) : SignedWord :=
  ⟨windowNat B x.pos s n, windowNat B x.neg s n⟩

def plus (x y : SignedWord) : SignedWord := ⟨x.pos+y.pos,x.neg+y.neg⟩
def minus (x y : SignedWord) : SignedWord := ⟨x.pos+y.neg,x.neg+y.pos⟩

def scale (x : SignedWord) (z : ℤ) : SignedWord :=
  ⟨z.toNat*x.pos + (-z).toNat*x.neg, z.toNat*x.neg + (-z).toNat*x.pos⟩

def Represents (x : SignedWord) (B n : ℕ) (f : ℕ → ℤ) : Prop :=
  x.val = pack B n f

theorem window_rep (x : SignedWord) (B s n : ℕ) :
    (x.window B s n).Represents B n (fun d ↦ x.entry B (s+d)) := by
  simp only [Represents,val,window,windowNat_eq,cast_packNat,entry,pack_sub]

theorem val_plus (x y : SignedWord) : (x.plus y).val = x.val+y.val := by
  simp only [val,plus,Nat.cast_add]
  ring

theorem val_minus (x y : SignedWord) : (x.minus y).val = x.val-y.val := by
  simp only [val,minus,Nat.cast_add]
  ring

theorem val_scale (x : SignedWord) (z : ℤ) : (x.scale z).val = z*x.val := by
  have e : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega
  calc
    _ = ((z.toNat : ℤ) - ((-z).toNat : ℤ))*x.val := by
      simp only [val,scale,Nat.cast_add,Nat.cast_mul]
      ring
    _ = _ := by rw [e]

variable {B n : ℕ} {x y : SignedWord} {f g : ℕ → ℤ}

theorem Represents.plus (h : x.Represents B n f) (k : y.Represents B n g) :
    (x.plus y).Represents B n (fun d ↦ f d + g d) := by
  unfold Represents at *
  rw [val_plus,h,k]
  simp only [pack,add_mul,sum_add_distrib]

theorem Represents.minus (h : x.Represents B n f) (k : y.Represents B n g) :
    (x.minus y).Represents B n (fun d ↦ f d - g d) := by
  unfold Represents at *
  rw [val_minus,h,k,pack_sub]

theorem Represents.scale (h : x.Represents B n f) (z : ℤ) :
    (x.scale z).Represents B n (fun d ↦ z*f d) := by
  unfold Represents at *
  rw [val_scale,h]
  simp only [pack,mul_sum,mul_assoc]

/-- Equal differences need not give equal windows. A borrow across the
left boundary is lost if the two representatives are changed first. -/
theorem borrow (h : 1 < B) :
    (⟨B,B-1⟩ : SignedWord).val = (⟨1,0⟩ : SignedWord).val ∧
    ((⟨B,B-1⟩ : SignedWord).window B 1 1).val = 1 ∧
    ((⟨1,0⟩ : SignedWord).window B 1 1).val = 0 := by
  constructor
  · simp only [val]
    omega
  have p : 0 < B := by omega
  simp only [val,window,windowNat,pow_one,Nat.div_self p,Nat.div_eq_of_lt h,
    Nat.div_eq_of_lt (by omega : B-1 < B),Nat.zero_div,Nat.mod_eq_of_lt h,
    Nat.zero_mod,Nat.cast_one,Nat.cast_zero,sub_zero,and_self]

end SignedWord

/-- Integer profiles in the units of the target H. The two theta
tables are independent rounded factors. -/
structure UpperTables where
  tau : SignedWord
  xi : SignedWord
  zMinus : SignedWord
  zPlus : SignedWord
  theta : SignedWord
  eta : SignedWord
  u : SignedWord
  w : SignedWord

namespace UpperTables
open Ruler170.Spectral

variable (T : UpperTables)

def coeff (B i d : ℕ) : ℤ :=
  T.tau.entry B d +
    T.theta.entry B i * (T.xi.entry B d + T.zMinus.entry B (2*i+d)) +
    T.eta.entry B i * T.zPlus.entry B (2*i+d) -
    T.u.entry B i * T.u.entry B (i+d) - T.w.entry B i * T.w.entry B (i+d)

def row (B i n : ℕ) : SignedWord :=
  let first := T.tau.window B 0 n
  let second := ((T.xi.window B 0 n).plus (T.zMinus.window B (2*i) n)).scale (T.theta.entry B i)
  let third := (T.zPlus.window B (2*i) n).scale (T.eta.entry B i)
  let fourth := (T.u.window B i n).scale (T.u.entry B i)
  let fifth := (T.w.window B i n).scale (T.w.entry B i)
  ((((first.plus second).plus third).minus fourth).minus fifth)

theorem row_val (B i n : ℕ) : (T.row B i n).val = pack B n (T.coeff B i) := by
  have first := T.tau.window_rep B 0 n
  have second := ((T.xi.window_rep B 0 n).plus
    (T.zMinus.window_rep B (2*i) n)).scale (T.theta.entry B i)
  have third := (T.zPlus.window_rep B (2*i) n).scale (T.eta.entry B i)
  have fourth := (T.u.window_rep B i n).scale (T.u.entry B i)
  have fifth := (T.w.window_rep B i n).scale (T.w.entry B i)
  have e := ((((first.plus second).plus third).minus fourth).minus fifth)
  simp only [SignedWord.Represents,Nat.zero_add] at e
  unfold row coeff
  exact e

def matrix (i j : Cell) : ℤ := if i ≤ j then T.coeff rowBase i.val (j.val-i.val) else 0

def code (i : Cell) : SignedWord := T.row rowBase i.val (1416-i.val)

theorem code_eq (i : Cell) :
    (T.code i).val = pack rowBase (1416-i.val) (upperRow T.matrix i) := by
  rw [code,row_val]
  unfold pack
  refine sum_congr rfl fun d hd ↦ ?_
  have h : i.val+d < 1416 := by
    have := mem_range.mp hd
    omega
  have ij : i ≤ (⟨i.val+d,h⟩ : Cell) := Nat.le_add_right _ _
  rw [upperRow,dite_eq_left h,matrix,ite_eq_left ij]
  simp only [Nat.add_sub_cancel_left]

theorem code_model (i : Cell) :
    (((T.code i).pos : ℤ) - ((T.code i).neg : ℤ)) ≡
      pack rowBase (1416-i.val) (upperRow T.matrix i) [ZMOD (rowBase : ℤ)^(1416-i.val)] := by
  rw [← T.code_eq i]
  exact Int.ModEq.rfl

end UpperTables

end Ruler170.Gram.Digits

namespace Ruler170.Wirtinger.Trace
open Ruler170.Spectral Ruler170.Gram.Digits

theorem UpperTest.of_tables {M : Form} {T : UpperTables} {U : ℕ → ℕ → ℕ}
    {b : ℤ} {c t : ℕ}
    (cap : c ≤ 2^32) (budget : (2:ℤ)^t ≤ 2*(c : ℤ))
    (hH : ∀ i j, i ≤ j → |T.matrix i j| ≤ 2^70) (size : ∀ r < 1416, ∀ k < 1416, U r k < 2^29)
    (e : ∀ i j, i ≤ j → |2^60*M i j-T.matrix i j| ≤ (b : ℝ))
    (rows : ∀ i : Cell, ∃ K : ℕ,
      let n := 1416-i.val
      let A := (T.code i).pos + rowPlus n c (sumsRow U K i)
      let D := (T.code i).neg + rowMinus n K (dotRow U K i)
      let X := remainder rowBase n A D
      8*K ≤ 1416 ∧ (∀ k : Cell, 8*K ≤ k.val → factor U i k = 0) ∧
      1416*b + 1416*(c : ℤ) ≤ ((X % rowBase : ℕ) : ℤ) ∧ 2 * (X % rowBase) < rowBase ∧
      (X / rowBase &&& mask rowBase (n-1) t) = X / rowBase) :
    UpperTest M := by
  apply UpperTest.of_model cap budget hH size e
  intro i
  obtain ⟨K,width,tail,diag,half,test⟩ := rows i
  exact ⟨K,(T.code i).pos,(T.code i).neg,width,tail,T.code_model i,diag,half,test⟩

end Ruler170.Wirtinger.Trace

#check @Ruler170.Gram.Digits.windowNat_eq
#check @Ruler170.Gram.Digits.SignedWord.borrow
#check @Ruler170.Gram.Digits.UpperTables.row_val
#check @Ruler170.Gram.Digits.UpperTables.code_eq
#check @Ruler170.Wirtinger.Trace.UpperTest.of_tables
#print axioms Ruler170.Gram.Digits.windowNat_eq
#print axioms Ruler170.Gram.Digits.SignedWord.window_rep
#print axioms Ruler170.Gram.Digits.SignedWord.borrow
#print axioms Ruler170.Gram.Digits.UpperTables.row_val
#print axioms Ruler170.Gram.Digits.UpperTables.code_eq
#print axioms Ruler170.Wirtinger.Trace.UpperTest.of_tables
