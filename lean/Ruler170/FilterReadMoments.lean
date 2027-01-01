module

public import Ruler170.FilterMomentBook

/-! Cotas verificadas de los momentos ordinarios y absolutos en la semirrecta positiva. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

namespace Panel

def ordinary (p : Panel) (j : ℕ) := 2*∫ x in (0:ℝ)..1, p.P x*x^j
def modulus (p : Panel) (j : ℕ) := 2*∫ x in (0:ℝ)..1, |p.P x*x^j|

end Panel

def fee (i : ℤ) := (i:ℝ)/10000000000

namespace Prim

variable (t : Prim) (p : Panel) (j : ℕ) (s : Split)

def below (l : ℤ) := decide
  (2*alt (0::t.q) 0 s.cuts*10000000000+4*t.gridDen p ≤ l*t.gridDen p)

def positive (l : ℤ) := decide
  (0 ≤ value 1 (0::t.q) ∧ 2*value 1 (0::t.q)*10000000000 ≤ l*t.den p)

def norm := decide (2*value 1 (0::t.q) = t.den p)

theorem ordinary_eq (a : p.Sound) (b : t.check p j = true) :
    p.ordinary j = 2*(value 1 (0::t.q):ℝ)/t.den p := by
  rw [Panel.ordinary,t.at_real p j a b,value_cast,Int.cast_one,
    show eval (0::t.q) 0 = 0 by simp [eval],zero_div,sub_zero,mul_div_assoc]

theorem unit_mass (a : p.Sound) (b : t.check p 0 = true) (h : t.norm p = true) :
    p.ordinary 0 = 1 := by
  rw [t.ordinary_eq p 0 a b,div_eq_iff (t.den_pos p 0 a b).ne',one_mul]
  exact_mod_cast of_decide_eq_true h

theorem limits (a : p.Sound) (b : t.check p j = true) {l : ℤ} (h : t.positive p l = true) :
    p.ordinary j ∈ Icc (0:ℝ) (fee l) := by
  have K := t.den_pos p j a b
  obtain ⟨u,v⟩ := of_decide_eq_true h
  have w : 0 ≤ (value 1 (0::t.q):ℝ) := by exact_mod_cast u
  rw [t.ordinary_eq p j a b,mem_Icc,fee,div_le_div_iff₀ K (by norm_num)]
  exact ⟨by positivity,by exact_mod_cast v⟩

theorem absolute (a : p.Sound) (b : t.check p j = true)
    (u : s.check p = true) (o : ordered 0 s.cuts = true) {l : ℤ} (h : t.below p s l = true) :
    p.modulus j ≤ fee l := by
  have K := t.grid_pos p j a b
  have H (x : ℝ) (hx : x ∈ Icc (grid 0) (grid radixX)) : fits s.cuts x (p.P x*x^j) := by
    rw [grid_first,grid_last] at hx
    obtain ⟨w,n,r⟩ := s.close p a u hx
    have X := pow_nonneg hx.1 j
    refine ⟨w*x^j,mul_nonneg n X,?_⟩
    rw [show p.P x*x^j-w*x^j*chain s.cuts x = (p.P x-w*chain s.cuts x)*x^j by ring,
      abs_mul,abs_of_nonneg X]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans r
  have E := absolute_bound (f:=fun x ↦ p.P x*x^j)
    (p.P_cont.mul (continuous_id.pow j)) (t.at_grid p j a b) o H
  rw [grid_first,grid_last,← alt_eq] at E
  have J : 2*(alt (0::t.q) 0 s.cuts:ℝ)*10000000000+4*t.gridDen p ≤ l*(t.gridDen p:ℝ) :=
    by exact_mod_cast of_decide_eq_true h
  unfold Panel.modulus
  refine (mul_le_mul_of_nonneg_left E (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold fee toll
  field_simp
  linarith only [J]

end Prim

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Prim.unit_mass
#check @Ruler170.FinitePoly.Prim.limits
#check @Ruler170.FinitePoly.Prim.absolute
#print axioms Ruler170.FinitePoly.Prim.unit_mass
#print axioms Ruler170.FinitePoly.Prim.limits
#print axioms Ruler170.FinitePoly.Prim.absolute
