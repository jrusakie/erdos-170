module

public import Ruler170.FocusReceipts

/-! Eliminación del centro y de la masa intermedia en las hojas.
Todas las comparaciones de márgenes se hacen sobre enteros. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Localization.Drift Windows Reduction
namespace Receipt

def due (d : Receipt) : ℤ :=
  max (3750*((d.a-d.b)*d.hi-(d.mid+d.bottom)*R))
      (690*((d.a-d.c)*d.hi-(d.last+d.bottom)*R))

def fit (d : Receipt) := decide (
  0 ≤ d.a ∧ d.a ≤ d.b ∧ d.a ≤ d.c ∧
  62192267400000 ≤ d.lo ∧ -63028717000000 ≤ d.hi ∧
  0 ≤ 100000000*d.sq+1622*d.lo ∧
  1622*d.due ≤ 441600*R^2+100000000*d.cut*R ∧
  1622*d.due ≤ 63281246*R^2+100000000*(d.a*d.hi+d.top*R))

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {d : Receipt}

theorem front_end : prefixSet true 720 = Icc 0 0.18 := by
  norm_num [prefixSet,closedAt,edge]

theorem rate (h : d.Earned μ) (b : d.a ≤ d.b) (c : d.a ≤ d.c) :
    windowRate μ * (R:ℝ)^2 ≤ d.due := by
  have E := high_bound h.high
  have F := stairs_bound h.bottom
  have G := stairs_bound h.mid
  have H := stairs_bound h.last
  rw [front_end,Int.cast_neg] at F
  rw [outer μ (show (0.18:ℝ) ≤ 0.2 by norm_num)
    (show prefixSet true 800 = Icc 0 0.2 by norm_num [prefixSet,closedAt,edge]),Int.cast_neg] at G
  rw [outer μ (show (0.18:ℝ) ≤ 0.22 by norm_num)
    (show prefixSet true 880 = Icc 0 0.22 by norm_num [prefixSet,closedAt,edge]),Int.cast_neg] at H
  have l := mul_le_mul_of_nonneg_right F rpos.le
  rw [windowRate,max_mul_of_nonneg _ _ (sq_nonneg _),due]
  push_cast
  apply max_le_max
  · have x : (d.a:ℝ) ≤ d.b := by exact_mod_cast b
    linarith only [mul_le_mul_of_nonneg_right E (sub_nonneg.mpr x),
      mul_le_mul_of_nonneg_right G rpos.le,l]
  have x : (d.a:ℝ) ≤ d.c := by exact_mod_cast c
  linarith only [mul_le_mul_of_nonneg_right E (sub_nonneg.mpr x),
    mul_le_mul_of_nonneg_right H rpos.le,l]

theorem finish (h : d.Earned μ) (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (e : d.fit = true) : Five μ := by
  rw [fit,decide_eq_true_eq] at e
  obtain ⟨a,b,c,lo,hi,sq,g,t⟩ := e
  have u := low_bound h.low
  have v := high_bound h.high
  have k := rate h b c
  have A : (0:ℝ) ≤ d.a := by exact_mod_cast a
  have l : (62192267400000:ℝ) ≤ d.lo := by exact_mod_cast lo
  have z : (-63028717000000:ℝ) ≤ d.hi := by exact_mod_cast hi
  have i : (0:ℝ) ≤ 100000000*d.sq+1622*d.lo := by exact_mod_cast sq
  have j : 1622*(d.due:ℝ) ≤ 441600*(R:ℝ)^2+100000000*d.cut*R := by exact_mod_cast g
  have o : 1622*(d.due:ℝ) ≤ 63281246*(R:ℝ)^2+100000000*((d.a:ℝ)*d.hi+d.top*R) := by
    exact_mod_cast t
  apply Five.of_windows hf hc (p := Focus.centre d.p) le_rfl
  · norm_num [R,C] at u
    linarith only [l,u]
  · have w : initial μ ≤ μ.real (prefixSet true 640) := by
      unfold initial
      norm_num [prefixSet,closedAt,edge]
      exact measureReal_mono (Ico_subset_Ico_right (by norm_num))
    norm_num [R,C] at v
    linarith only [v,w,z]
  · apply le_of_mul_le_mul_right _ rpos
    linarith only [spread_bound h.spread,u,i]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos rpos)
    linarith only [k,mul_le_mul_of_nonneg_right (gap_bound h.gap) rpos.le,j]
  · have w := stairs_bound h.top
    rw [front_end,Int.cast_neg] at w
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos rpos)
    linarith only [k,mul_le_mul_of_nonneg_right w rpos.le,mul_le_mul_of_nonneg_left v A,o]

end Receipt
end Ruler170.Focus
open Ruler170.Focus.Receipt
#check @finish
#print axioms rate
#print axioms finish
