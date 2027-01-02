module

public import Ruler170.TraceAxisPair

/-! Ejes de celdas abiertos, antes de la elección de las dos formas y de la varianza. -/

@[expose] public section
open Real MeasureTheory Set Finset
noncomputable section

namespace Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel Ruler170.Shares
open Ruler170.Gram.Digits Ruler170.Stationary

def coordinates (z r : ℕ) (i : Cell) : ℝ := (signed z i : ℝ) / 2^r

theorem scalar (z y r s : ℕ) :
    dot (Forms.step (coordinates z r)) (Forms.step (coordinates y s)) =
      ((∑ i : Cell, signed z i * signed y i : ℤ) : ℝ) / 2^(r+s) := by
  rw [against_step _ (step_frame _).signal,step_coeff,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordinates,coordinates,div_mul_div_comm,Int.cast_mul,pow_add]
  ring

variable {z y : ℕ} (p : Valid z y)

def Valid.axes (p : Valid z y) : Axes where
  u := Forms.step (coordinates z 30)
  v := Forms.step (coordinates y 29)
  one := (step_frame _).signal
  two := (step_frame _).signal
  uu := by rw [scalar,p.xx]; norm_num
  uv := by rw [scalar,p.xw]; norm_num
  vv := by rw [scalar,p.ww]; norm_num

def chosen : Axes := orthogonal_pair.axes

theorem rest_zero (f : Cell → ℝ) : Spectral.rest (Forms.step f) = 0 := by
  rw [Spectral.rest,step_weight,step_coeff,sub_self]

theorem Valid.small (p : Valid z y) : Forms.small p.axes := by
  norm_num [Forms.small,Valid.axes,rest_zero]

theorem directions : Forms.small chosen := orthogonal_pair.small

theorem inner_cell {i : Cell} (lo : 82 ≤ i.val) (hi : i.val < 1334) :
    cell i ⊆ Ioo b₀ 1 := by
  have E : (82 : ℝ) ≤ i.val := by exact_mod_cast lo
  have F : (i.val:ℝ)+1 ≤ 1334 := by exact_mod_cast (show i.val+1 ≤ 1334 from hi)
  have L := mul_le_mul_of_nonneg_right E dx_pos.le
  have R := mul_le_mul_of_nonneg_right F dx_pos.le
  have C : b₀ + 1252*dx = 1 := by rw [dx]; ring
  intro t ht
  change Spectral.origin + i.val*dx < t ∧ t < Spectral.origin + (i.val+1:ℝ)*dx at ht
  unfold Spectral.origin at ht
  constructor <;> linarith only [L,R,C,ht.1,ht.2]

theorem step_off {t : ℝ} (ht : t ∉ Ioo b₀ 1) {f : Cell → ℝ}
    (e : ∀ i : Cell, i.val < 82 ∨ 1334 ≤ i.val → f i = 0) : Forms.step f t = 0 := by
  rw [Forms.step,Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h : i.val < 82 ∨ 1334 ≤ i.val
  · rw [Pi.smul_apply,e i h,zero_smul]
  have H : t ∉ cell i := fun e ↦ ht (inner_cell (i := i) (by omega) (by omega) e)
  rw [Pi.smul_apply,Forms.unit,indicator_of_notMem H,smul_zero]

theorem Valid.outside (p : Valid z y) {t : ℝ} (ht : t ∉ Ioo b₀ 1) :
    p.axes.u t = 0 ∧ p.axes.v t = 0 := by
  simp only [Valid.axes]
  constructor
  · exact step_off (f := coordinates z 30) ht (fun i e ↦ by
      rw [coordinates,(p.off i e).1,Int.cast_zero,zero_div])
  exact step_off (f := coordinates y 29) ht (fun i e ↦ by
    rw [coordinates,(p.off i e).2,Int.cast_zero,zero_div])

theorem outside {t : ℝ} (ht : t ∉ Ioo b₀ 1) : chosen.u t = 0 ∧ chosen.v t = 0 :=
  orthogonal_pair.outside ht

theorem Valid.exact_u (p : Valid z y) (i : Cell) :
    2^30 * coeff p.axes.u i = (signed z i : ℝ) := by
  simp only [Valid.axes,step_coeff,coordinates]
  ring

theorem Valid.exact_w (p : Valid z y) (i : Cell) :
    2^30 * (coeff p.axes.v i / 2) = (signed y i : ℝ) := by
  simp only [Valid.axes,step_coeff,coordinates]
  ring

end Ruler170.Wirtinger.Trace.IntegerAxes
open Ruler170.Wirtinger.Trace.IntegerAxes
#check @directions
#print axioms directions
#print axioms outside
#print axioms Valid.exact_u
#print axioms Valid.exact_w
