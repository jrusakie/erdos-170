module

public import Ruler170.GramOctetSum
public import Ruler170.TraceAxisBudget

/-! Una máscara de datos y ocho certificados de fila por bloque. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

open Ruler170.Wirtinger.Trace Ruler170.Wirtinger.Trace.IntegerAxes

def readRow (T : UpperTables) (G : ℕ → ℕ) (c e : ℕ) : ℕ :=
  let i := 8*c+e
  let n := 1416-i
  let H := T.row rowBase i n
  let P := H.pos + rowPlus n (2^32) (sums G c e n)
  let D := H.neg + rowMinus n (c+1) (dots G c e n)
  remainder rowBase n P D

def acceptRow (n X : ℕ) : Bool :=
  decide (1416*(2827335405+2^32) ≤ X % rowBase) &&
  decide (2*(X % rowBase) < rowBase) &&
  ((X / rowBase &&& mask rowBase (n-1) 33) == X / rowBase)

def allFrom (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, n+1 => p i && allFrom p (i+1) n

theorem each {p : ℕ → Bool} {s n : ℕ} (e : allFrom p s n = true) :
    ∀ j, s ≤ j → j < s+n → p j = true := by
  induction n generalizing s with
  | zero => intro j h k; omega
  | succ n ih =>
    rw [allFrom,Bool.and_eq_true] at e
    intro j h k
    rcases h.eq_or_lt with rfl|a
    · exact e.1
    exact ih e.2 j a (by omega)

def test (T : UpperTables) (G : ℕ → ℕ) (c : ℕ) : Bool :=
  ((G c &&& mask (2^72) (8*(1416-8*c)) 29) == G c) &&
  allFrom (fun e ↦ acceptRow (1416-(8*c+e)) (readRow T G c e)) 0 8

def Part (T : UpperTables) (G : ℕ → ℕ) (s n : ℕ) : Prop :=
  ∀ c, s ≤ c → c < s+n → test T G c = true

variable {T : UpperTables} {G : ℕ → ℕ} {s m n : ℕ}

/-! Las mismas filas leídas con desplazamientos y máscaras. Todas las bases son
potencias de dos, así que cada lectura coincide con el cociente o el resto.
Las ocho filas de un bloque comparten el desplazamiento largo de cada tabla, y
las bandas se alinean hacia arriba para desplazar una sola vez cada suma. -/

namespace Quick

def low (n X : ℕ) : ℕ := X &&& 2^(576*n)-1
def nth (X i : ℕ) : ℕ := low (i+1) X >>> (576*i)
def slice (x : SignedWord) (p q n : ℕ) : SignedWord :=
  ⟨low n (x.pos >>> (576*p) >>> (576*q)),low n (x.neg >>> (576*p) >>> (576*q))⟩
def gap (x : SignedWord) (i : ℕ) : ℤ := (nth x.pos i : ℤ) - (nth x.neg i : ℤ)
def rest (n A D : ℕ) : ℕ := low n (A + (2^(576*n) - low n D))

private theorem power (n : ℕ) : rowBase^n = 2^(576*n) := (Nat.pow_mul 2 576 n).symm

theorem low_eq (n X : ℕ) : low n X = X % rowBase^n := by
  rw [low,Nat.and_two_pow_sub_one_eq_mod,power]

theorem nth_eq (X i : ℕ) : nth X i = digit rowBase X i := by
  rw [nth,low_eq,Nat.shiftRight_eq_div_pow,← power,pow_succ,Nat.mod_mul_right_div_self,digit]

theorem slice_eq (x : SignedWord) (p q n : ℕ) :
    slice x p q n = x.window rowBase (p+q) n := by
  simp only [slice,SignedWord.window,windowNat,low_eq,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,← pow_add,← Nat.mul_add,power]

theorem gap_eq (x : SignedWord) (i : ℕ) : gap x i = x.entry rowBase i := by
  simp only [gap,nth_eq,SignedWord.entry]

theorem rest_eq (n A D : ℕ) : rest n A D = remainder rowBase n A D := by
  rw [rest,low_eq,low_eq,remainder,power]

def row (T : UpperTables) (c e n : ℕ) : SignedWord :=
  let first := slice T.tau 0 0 n
  let second := ((slice T.xi 0 0 n).plus (slice T.zMinus (16*c) (2*e) n)).scale
    (gap T.theta (8*c+e))
  let third := (slice T.zPlus (16*c) (2*e) n).scale (gap T.eta (8*c+e))
  let fourth := (slice T.u (8*c) e n).scale (gap T.u (8*c+e))
  let fifth := (slice T.w (8*c) e n).scale (gap T.w (8*c+e))
  ((((first.plus second).plus third).minus fourth).minus fifth)

theorem row_eq (T : UpperTables) (c e n : ℕ) :
    row T c e n = T.row rowBase (8*c+e) n := by
  have E : 16*c+2*e = 2*(8*c+e) := by omega
  simp only [row,slice_eq,gap_eq,UpperTables.row,E,Nat.add_zero]

/-- La banda `a` sin sus filas anteriores al bloque `c`, alineada con el origen común. -/
def lift (G : ℕ → ℕ) (c a : ℕ) : ℕ :=
  (G a - (G a &&& 2^(4608*(c-a))-1)) <<< (4608*a)

/-- Las ocho primeras filas que conserva la banda `a` en el bloque `c`. -/
def block (G : ℕ → ℕ) (c a : ℕ) : ℕ :=
  (G a &&& 2^(4608*(c-a)+4608)-1) >>> (4608*(c-a))

def factor (G : ℕ → ℕ) (c a e : ℕ) : ℕ :=
  backwards 8 ((block G c a >>> (576*e)) &&& (2^(72*8)-1))

theorem lift_eq {a c : ℕ} (h : a ≤ c) (G : ℕ → ℕ) :
    lift G c a = strip G c a * 2^(4608*c) := by
  rw [lift,Nat.and_two_pow_sub_one_eq_mod,← Nat.div_mul_self_eq_mod_sub_self,
    Nat.shiftLeft_eq,mul_assoc,← pow_add,show 4608*(c-a)+4608*a = 4608*c by omega,
    strip,Nat.shiftRight_eq_div_pow]

theorem factor_eq (G : ℕ → ℕ) (c a e : ℕ) : factor G c a e = multiplier (strip G c a) e := by
  have E : block G c a = strip G c a &&& (2^(72*64)-1) := by
    rw [block,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,strip,pow_add,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mod_mul_right_div_self]
  rw [factor,multiplier,takeRow,E]

theorem total_lift {f g : ℕ → ℕ} {k n : ℕ} (h : ∀ a < n, f a = g a * 2^k) :
    total f n >>> k = total g n := by
  have E : total f n = total g n * 2^k := by
    rw [total_eq,total_eq,sum_mul]
    exact sum_congr rfl fun a m ↦ h a (mem_range.mp m)
  rw [E,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

def sums (G : ℕ → ℕ) (c e n : ℕ) : ℕ :=
  pick n e (ones (2^72) 8 * (total (lift G c) (c+1) >>> (4608*c)))

def dots (G : ℕ → ℕ) (c e n : ℕ) : ℕ :=
  pick n e (total (fun a ↦ factor G c a e * lift G c a) (c+1) >>> (4608*c))

theorem sums_eq (G : ℕ → ℕ) (c e n : ℕ) : sums G c e n = Octets.sums G c e n := by
  rw [sums,Octets.sums,total_lift fun a h ↦ lift_eq (Nat.le_of_lt_succ h) G]

theorem dots_eq (G : ℕ → ℕ) (c e n : ℕ) : dots G c e n = Octets.dots G c e n := by
  rw [dots,Octets.dots,total_lift fun a h ↦ by
    rw [factor_eq,lift_eq (Nat.le_of_lt_succ h),← mul_assoc]]

def read (T : UpperTables) (G : ℕ → ℕ) (c e : ℕ) : ℕ :=
  let n := 1416-(8*c+e)
  let H := row T c e n
  let P := H.pos + rowPlus n (2^32) (sums G c e n)
  let D := H.neg + rowMinus n (c+1) (dots G c e n)
  rest n P D

theorem read_eq (T : UpperTables) (G : ℕ → ℕ) (c e : ℕ) : read T G c e = readRow T G c e := by
  simp only [read,row_eq,rest_eq,sums_eq,dots_eq,readRow]

def test (T : UpperTables) (G : ℕ → ℕ) (c : ℕ) : Bool :=
  ((G c &&& mask (2^72) (8*(1416-8*c)) 29) == G c) &&
  allFrom (fun e ↦ acceptRow (1416-(8*c+e)) (read T G c e)) 0 8

theorem test_eq (T : UpperTables) (G : ℕ → ℕ) : test T G = Octets.test T G := by
  funext c
  simp only [test,read_eq,Octets.test]

end Quick

theorem checked (e : allFrom (Quick.test T G) s n = true) : Part T G s n := by
  rw [Quick.test_eq] at e
  exact each e

theorem Part.join (a : Part T G s m) (b : Part T G (s+m) n) :
    Part T G s (m+n) := by
  intro c l u
  rcases lt_or_ge c (s+m) with h|h
  · exact a c l h
  exact b c h (by omega)

theorem Part.valid (h : Part T G 0 177) : Valid G := by
  intro a ha
  have E := h a (by omega) (by omega)
  rw [test,Bool.and_eq_true,beq_iff_eq] at E
  exact E.1

theorem Part.row (h : Part T G 0 177) (i : Cell) :
    let n := 1416-i.val
    let P := (T.code i).pos + rowPlus n (2^32) (sumsRow (data G) (i.val/8+1) i)
    let D := (T.code i).neg + rowMinus n (i.val/8+1) (dotRow (data G) (i.val/8+1) i)
    acceptRow n (remainder rowBase n P D) = true := by
  have E := h (i.val/8) (by omega) (by omega)
  rw [test,Bool.and_eq_true] at E
  have F := each E.2 (i.val%8) (by omega) (by omega)
  have l : 8*(i.val/8)+i.val%8 = i.val := by omega
  rw [readRow,l,h.valid.dots_eq l (by omega),h.valid.sums_eq l] at F
  exact F

/-- La prueba del signo requiere sólo la tabla ya certificada y las 177
    bandas. Ningún menor principal ni autovalor se toma como premisa. -/
theorem Part.upper {d : Six} {Z : Ruler170.Borel.Test} {r : ℝ}
    (h : Part d.full G 0 177) (e : d.ValidFor Z r) :
    UpperTest ((plan Z).sign 0.6219 r) := by
  apply e.upper (c := 2^32) (t := 33) le_rfl (by norm_num) h.valid.size
  intro i
  have a := h.row i
  simp only [acceptRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
  refine ⟨i.val/8+1,by omega,tail G i,?_,a.1.2,a.2⟩
  have b := a.1.1
  omega

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @checked
#check @Part.join
#check @Part.upper
#print axioms checked
#print axioms Part.valid
#print axioms Part.row
#print axioms Part.upper
