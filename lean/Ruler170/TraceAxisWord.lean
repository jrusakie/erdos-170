module

public import Ruler170.GramAllowances

/-! Prueba entera de ortogonalidad de dos vectores de 1416 entradas. Datos sesgados a 27 bits. -/

@[expose] public section
open Real MeasureTheory Set Finset
noncomputable section

namespace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel Ruler170.Shares
open Ruler170.Gram.Digits Ruler170.Stationary

def component (X : ℕ) (i : ℕ) := Gram.Digits.digit (2^27) X i
def signed (X : ℕ) (i : Cell) : ℤ := (component X i.val : ℤ) - 2^26

theorem signed_range (X : ℕ) (i : Cell) : |signed X i| ≤ 2^26 := by
  have E : component X i.val < 2^27 := Nat.mod_lt _ (by decide)
  rw [signed,abs_le]
  omega

/-- Profundidad 177 + 8 en los cálculos por reducción. -/
def addUp (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i z ↦ z + f i) n

theorem addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

def total (f : ℕ → ℕ) : ℕ :=
  addUp (fun a ↦ addUp (fun k ↦ f (8*a+k)) 8) 177

theorem total_eq (f : ℕ → ℕ) : total f = ∑ i ∈ Finset.range 1416, f i := by
  simp only [total,addUp_eq]
  exact (blocks8 177 f).symm

def test (X Y z : ℕ) : Bool :=
  decide (total (fun k ↦ component X k * component Y k) + 1416*(2^26)^2 =
    z + 2^26*(total (component X) + total (component Y)))

theorem test_sound {X Y z : ℕ} (e : test X Y z = true) :
    ∑ i : Cell, signed X i * signed Y i = (z : ℤ) := by
  rw [test,decide_eq_true_eq,total_eq,total_eq,total_eq] at e
  have h := congrArg (Nat.cast : ℕ → ℤ) e
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow] at h
  unfold signed
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ((component X k : ℤ) - 2^26)*((component Y k : ℤ) - 2^26)) 1416,remove_bias]
  rw [Nat.cast_ofNat]
  linarith only [h]

def trim (X s : ℕ) : Bool :=
  decide (windowNat (2^27) X s 82 = 2^26 * ones (2^27) 82)

theorem trim_zero {X s : ℕ} (e : trim X s = true) {i : Cell}
    (l : s ≤ i.val) (u : i.val < s+82) : signed X i = 0 := by
  rw [trim,decide_eq_true_eq,windowNat_eq,ones_eq (by decide)] at e
  have H : packNat (2^27) 82 (fun _ ↦ 2^26) = 2^26 * packNat (2^27) 82 (fun _ ↦ 1) := by
    simp only [packNat,mul_sum,one_mul]
  rw [← H] at e
  have d : i.val-s < 82 := by omega
  have A := congrArg (fun Z ↦ Gram.Digits.digit (2^27) Z (i.val-s)) e
  rw [digit_packNat (B := 2^27) (f := fun j ↦ Gram.Digits.digit (2^27) X (s+j))
      (by decide) (fun _ _ ↦ Nat.mod_lt _ (by decide)) d,
    digit_packNat (B := 2^27) (f := fun _ ↦ 2^26) (by decide)
      (fun _ _ ↦ by decide) d, Nat.add_sub_of_le l] at A
  rw [signed,component,A,Nat.cast_pow,Nat.cast_ofNat,sub_self]

def checked (X W : ℕ) : Bool :=
  test X X (2^60) && test X W 0 && test W W (2^58) &&
  trim X 0 && trim X 1334 && trim W 0 && trim W 1334

structure Valid (X W : ℕ) : Prop where
  xx : ∑ i : Cell, signed X i * signed X i = 2^60
  xw : ∑ i : Cell, signed X i * signed W i = 0
  ww : ∑ i : Cell, signed W i * signed W i = 2^58
  off : ∀ i : Cell, i.val < 82 ∨ 1334 ≤ i.val → signed X i = 0 ∧ signed W i = 0

theorem checked_sound {X W : ℕ} (e : checked X W = true) : Valid X W := by
  simp only [checked,Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,u⟩,v⟩,r⟩,t⟩ := e
  refine ⟨by simpa only [Nat.cast_pow,Nat.cast_ofNat] using test_sound a,
    by simpa only [Nat.cast_zero] using test_sound b,
    by simpa only [Nat.cast_pow,Nat.cast_ofNat] using test_sound c,?_⟩
  rintro i (l|l)
  · exact ⟨trim_zero u (Nat.zero_le _) l, trim_zero r (Nat.zero_le _) l⟩
  exact ⟨trim_zero v l i.isLt,trim_zero t l i.isLt⟩

end Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Wirtinger.Trace.IntegerAxes
#check @checked_sound
#print axioms signed_range
#print axioms test_sound
#print axioms checked_sound
