module

public import Ruler170.FilterCompose

/-! Conversión íntegra a potencias divididas para certificar convoluciones de grado alto. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def grow : List ℤ → ℕ → ℕ → List ℤ
  | [],_,_ => []
  | a::p,k,n => ((n:ℤ)*a)::grow p (k+1) ((k+1)*n)

def jet (p : List ℤ) := grow p 0 1

theorem grow_val (p : List ℤ) (i : ℕ) (x : ℝ) :
    val (grow p i i.factorial) i x = x^i * eval p x := by
  induction p generalizing i with
  | nil => simp [grow,val,eval]
  | cons a p ih =>
    rw [grow,val,← Nat.factorial_succ,ih,pow_succ,eval,Int.cast_mul,Int.cast_natCast]
    have H : 0 < (i.factorial:ℝ) := by exact_mod_cast i.factorial_pos
    field_simp

theorem jet_eval (p : List ℤ) (x : ℝ) : E (jet p) x = eval p x := by
  simpa only [pow_zero,one_mul,Nat.factorial_zero,E,jet] using grow_val p 0 x

def conv (p q r : List ℤ) (m : ℤ) :=
  let a := code (jet p)
  let b := code (jet q)
  let w := code (jet r)
  decide (|m| *(a.cap*b.cap)+w.cap < base ∧ m*(base*a.num*b.num) = w.num)

theorem conv_eq {p q r : List ℤ} {m : ℤ} (e : conv p q r m = true) (t : ℝ) :
    (m:ℝ) * (∫ x in (0:ℝ)..t, eval p x * eval q (t-x)) = eval r t := by
  obtain ⟨h,a⟩ := of_decide_eq_true e
  have H := same (p:=mul m (times (jet p) (jet q))) (q:=jet r)
    (by rw [sumAbs_mul];exact lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_left (sumAbs_times _ _) (abs_nonneg m)) le_rfl) h)
    (by rw [word_mul,word_times];exact a) t
  simp_rw [← jet_eval,product,← E_mul]
  exact H.2

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.jet_eval
#check @Ruler170.FinitePoly.conv_eq
#print axioms Ruler170.FinitePoly.jet_eval
#print axioms Ruler170.FinitePoly.conv_eq
