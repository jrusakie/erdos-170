module

public import Ruler170.FilterPanel

/-! Aproximación certificada del perfil por un producto con cambios de signo prescritos. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

def radixX : ℤ := 2^112
def grid (i : ℤ) := (i:ℝ)/radixX
def toll : ℝ := 1/10000000000

theorem radix_pos : 0 < (radixX:ℝ) := by unfold radixX; positivity

theorem grid_mono {i j : ℤ} (h : i ≤ j) : grid i ≤ grid j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) radix_pos.le

theorem grid_last : grid radixX = 1 := div_self radix_pos.ne'

theorem grid_first : grid 0 = 0 := by simp [grid]

def chain : List ℤ → ℝ → ℝ
  | [],_ => 1
  | i::ps,x => ((i:ℝ)-radixX*x)*chain ps x

def row : List ℤ → Code
  | [] => C 1
  | i::ps => (C i-C radixX*X)*row ps

theorem row_eval (ps : List ℤ) (x : ℝ) : Rep x (row ps) (chain ps x) := by
  induction ps with
  | nil => simpa [chain,row] using rep_C x 1
  | cons i ps ih =>
    rw [row,chain]
    exact ((rep_C x i).minus ((rep_C x radixX).times (rep_X x))).times ih

def fits (ps : List ℤ) (x y : ℝ) := ∃ v : ℝ, 0 ≤ v ∧ |y-v*chain ps x| ≤ toll

structure Split where
  cuts : List ℤ
  left : List ℤ
  rem : List ℤ
  cert : Duo

namespace Split

variable (s : Split) (p : Panel)

def unit : ℤ := radixX^(s.cuts.length+1)

def check :=
  s.cert.test (code s.left) (C 1) &&
  equal (C s.unit*code p.main) (C p.d*(code s.left*row s.cuts)+code s.rem) &&
  decide (10000000000*sumAbs s.rem ≤ p.d*s.unit)

theorem close (k : p.Sound) (t : s.check p = true)
    {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : fits s.cuts x (p.P x) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨g,f⟩,r⟩ := t
  have H := s.cert.ok g h (rep x _) (rep_C x 1) (by norm_num)
  have E := ((rep_C x s.unit).times (rep x p.main)).eq
    (((rep_C x p.d).times ((rep x s.left).times (row_eval s.cuts x))).plus (rep x s.rem)) f
  have J : 0 < (s.unit:ℝ) := by rw [unit,Int.cast_pow]; exact pow_pos radix_pos _
  have K := k.dpos
  refine ⟨eval s.left x/s.unit,div_nonneg H J.le,?_⟩
  have B : 10000000000*(sumAbs s.rem:ℝ) ≤ p.d*(s.unit:ℝ) := by exact_mod_cast r
  have L : p.P x - eval s.left x/s.unit*chain s.cuts x =
      eval s.rem x / (p.d*s.unit) := by
    unfold Panel.P
    field_simp
    linarith only [E]
  rw [L,abs_div,abs_of_pos (mul_pos K J),toll,div_le_div_iff₀ (mul_pos K J) (by norm_num)]
  linarith only [B,radius s.rem h]

end Split

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Split.close
#print axioms Ruler170.FinitePoly.Split.close
