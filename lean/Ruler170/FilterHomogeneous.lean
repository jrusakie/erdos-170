module

public import Ruler170.FilterPositive

/-! Cambio de variable homogéneo con denominadores independientes en los dos extremos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

structure End where
  num : ℤ
  den : ℤ

def End.point (a : End) := (a.num:ℝ)/a.den

def hom (a b : Code) : List ℤ → Code × Code
  | [] => (C 1,C 0)
  | r::p =>
    let t := hom a b p
    let d := b*t.1
    (d,C r*d + a*t.2)

theorem hom_rep {z x y t : ℝ} {a b : Code} (h : Rep z a x) (g : Rep z b y)
    (u : x = y*t) (v : 0 < y) (p : List ℤ) :
    ∃ w : ℝ, 0 < w ∧ Rep z (hom a b p).1 w ∧ Rep z (hom a b p).2 (w*eval p t) := by
  induction p with
  | nil =>
    refine ⟨1,one_pos,?_,?_⟩
    · simpa only [hom,Int.cast_one] using rep_C z 1
    simpa only [hom,eval,one_mul,Int.cast_zero] using rep_C z 0
  | cons r p ih =>
    obtain ⟨w,W,D,Q⟩ := ih
    refine ⟨y*w,mul_pos v W,g.times D,?_⟩
    rw [eval,show y*w*(r+t*eval p t) = r*(y*w)+x*(w*eval p t) by rw [u];ring]
    exact ((rep_C _ _).times (g.times D)).plus (h.times Q)

def certify (l r : End) (p : List ℤ) :=
  decide (0 < l.den ∧ 0 < r.den ∧ l.num*r.den < r.num*l.den) &&
    nonnegative (hom (C l.num+C r.num*X) (C l.den+C r.den*X) p).2 (p.length+1)

theorem certify_ok {l r : End} {p : List ℤ} (q : certify l r p = true)
    {t : ℝ} (h : t ∈ Icc l.point r.point) : 0 ≤ eval p t := by
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨a,b,c⟩,e⟩ := q
  have A : 0 < (l.den:ℝ) := by exact_mod_cast a
  have B : 0 < (r.den:ℝ) := by exact_mod_cast b
  have P : l.point < r.point := (div_lt_div_iff₀ A B).mpr (by exact_mod_cast c)
  have C₁ := isClosed_le (continuous_const (y:=(0:ℝ))) (eval_cont p)
  apply (show Icc l.point r.point ⊆ {z : ℝ | 0 ≤ eval p z} from ?_) h
  rw [← closure_Ico P.ne]
  refine closure_minimal ?_ C₁
  intro t u
  have m := (div_le_iff₀ A).mp u.1
  have n := (lt_div_iff₀ B).mp u.2
  let z := (t*l.den-l.num)/(r.num-t*r.den)
  have Z : 0 ≤ z := div_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr n.le)
  have H : z*(r.num-t*r.den) = t*l.den-l.num := div_mul_cancel₀ _ (sub_pos.mpr n).ne'
  have E : l.num+(r.num:ℝ)*z = (l.den+(r.den:ℝ)*z)*t := by linarith only [H]
  obtain ⟨w,W,_,Q⟩ := hom_rep ((rep_C z l.num).plus ((rep_C z r.num).times (rep_X z)))
    ((rep_C z l.den).plus ((rep_C z r.den).times (rep_X z))) E (by positivity) p
  exact nonneg_of_mul_nonneg_right (Q.nonneg e Z) W

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.hom_rep
#check @Ruler170.FinitePoly.certify_ok
#print axioms Ruler170.FinitePoly.hom_rep
#print axioms Ruler170.FinitePoly.certify_ok
