module

public import Ruler170.FilterWord

/-! Cálculo con polinomios sin desplegar el vector de coeficientes del producto. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def prod : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | a::p,q => add (mul a q) (0::prod p q)

theorem prod_word (p q : List ℤ) : word (prod p q) = word p*word q := by
  induction p with
  | nil => simp [prod,word]
  | cons a p ih => rw [prod,word_add,word_mul,word,word,ih]; ring

theorem prod_eval (p q : List ℤ) (x : ℝ) :
    eval (prod p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [prod,eval]
  | cons a p ih => rw [prod,eval_add,eval_mul,eval,eval,ih,Int.cast_zero]; ring

theorem prod_bound (p q : List ℤ) : sumAbs (prod p q) ≤ sumAbs p * sumAbs q := by
  induction p with
  | nil => simp [prod,sumAbs]
  | cons a p ih =>
    rw [prod]
    apply (sumAbs_add _ _).trans
    rw [sumAbs_mul,sumAbs,abs_zero,zero_add,sumAbs,add_mul]
    exact add_le_add le_rfl ih

structure Code where
  num : ℤ
  cap : ℤ

def code (p : List ℤ) : Code := ⟨word p,sumAbs p⟩
def C (k : ℤ) : Code := ⟨k,|k|⟩
def X : Code := ⟨base,1⟩

instance : Add Code := ⟨fun a b ↦ ⟨a.num+b.num,a.cap+b.cap⟩⟩
instance : Sub Code := ⟨fun a b ↦ ⟨a.num-b.num,a.cap+b.cap⟩⟩
instance : Mul Code := ⟨fun a b ↦ ⟨a.num*b.num,a.cap*b.cap⟩⟩

def Rep (x : ℝ) (a : Code) (y : ℝ) :=
  ∃ p, word p = a.num ∧ sumAbs p ≤ a.cap ∧ eval p x = y

variable {a b : Code} {x y z : ℝ}

theorem rep (x : ℝ) (p : List ℤ) : Rep x (code p) (eval p x) := ⟨p,rfl,le_rfl,rfl⟩

theorem rep_C (x : ℝ) (k : ℤ) : Rep x (C k) k :=
  ⟨[k],by simp [C,word],by simp [sumAbs,C],by simp [eval]⟩

theorem rep_X (x : ℝ) : Rep x X x :=
  ⟨[0,1],by simp [X,word],by simp [sumAbs,X],by simp [eval]⟩

theorem Rep.plus (f : Rep x a y) (g : Rep x b z) : Rep x (a+b) (y+z) := by
  obtain ⟨p,h,s,r⟩ := f
  obtain ⟨q,k,t,u⟩ := g
  exact ⟨add p q,by rw [word_add,h,k]; rfl,(sumAbs_add _ _).trans (add_le_add s t),
    by rw [eval_add,r,u]⟩

theorem Rep.minus (f : Rep x a y) (g : Rep x b z) : Rep x (a-b) (y-z) := by
  obtain ⟨p,h,s,r⟩ := f
  obtain ⟨q,k,t,u⟩ := g
  refine ⟨add p (mul (-1) q),?_,(sumAbs_add _ _).trans ?_,?_⟩
  · change _ = a.num-b.num
    rw [word_add,word_mul,h,k,neg_one_mul,sub_eq_add_neg]
  · rw [sumAbs_mul,abs_neg,abs_one,one_mul]
    exact add_le_add s t
  rw [eval_add,eval_mul,r,u,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg]

theorem Rep.times (f : Rep x a y) (g : Rep x b z) : Rep x (a*b) (y*z) := by
  obtain ⟨p,h,s,r⟩ := f
  obtain ⟨q,k,t,u⟩ := g
  exact ⟨prod p q,by rw [prod_word,h,k]; rfl,(prod_bound p q).trans
    (mul_le_mul s t (sumAbs_pos q) ((sumAbs_pos p).trans s)),by rw [prod_eval,r,u]⟩

def equal (a b : Code) : Bool := decide (a.cap+b.cap < base ∧ a.num = b.num)

theorem Rep.eq (f : Rep x a y) (g : Rep x b z) (e : equal a b = true) : y = z := by
  obtain ⟨p,h,s,rfl⟩ := f
  obtain ⟨q,k,t,rfl⟩ := g
  obtain ⟨l,m⟩ := of_decide_eq_true e
  exact (same ((add_le_add s t).trans_lt l) (h.trans (m.trans k.symm)) x).1

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Rep.plus
#check @Ruler170.FinitePoly.Rep.minus
#check @Ruler170.FinitePoly.Rep.times
#check @Ruler170.FinitePoly.Rep.eq
#print axioms Ruler170.FinitePoly.Rep.plus
#print axioms Ruler170.FinitePoly.Rep.minus
#print axioms Ruler170.FinitePoly.Rep.times
#print axioms Ruler170.FinitePoly.Rep.eq
