module

public import Ruler170.TraceSign

/-! Margen de Schur para la forma conjunta del núcleo sobre dos veces la proyección más su resto. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)
open Ruler170.Shares

namespace Joint

theorem gap_box : gap 0.6219 ∈ Icc 0.019 0.0263 := by
  let t : ℝ := √0.95/2
  have t2 : t^2 = 0.95/4 := by unfold t; rw [div_pow,sq_sqrt (by norm_num)]; norm_num
  have ht : 0 ≤ t := by unfold t; positivity
  have c := Real.one_sub_sq_div_two_le_cos (x := t)
  rw [t2] at c
  have s := Real.sin_ge_sub_cube ht
  rw [show t^3 = t * t^2 by ring,t2] at s
  have a : 0.553 ≤ cos (√0.95) := by
    rw [show √0.95 = 2*t by unfold t; ring,cos_two_mul]
    linarith only [pow_le_pow_left₀ (by norm_num) c 2]
  have b : cos (√0.95) ≤ 0.5625 := by
    rw [show √0.95 = 2*t by unfold t; ring,cos_two_mul_eq_one_sub]
    linarith only [pow_le_pow_left₀ (show 0 ≤ t - t * (0.95/4)/6 by linarith only [ht]) s 2,t2]
  have κl : 0.553^2 ≤ κ := pow_le_pow_left₀ (by norm_num) a 2
  have κh : κ ≤ 0.5625^2 := pow_le_pow_left₀ (by linarith only [a]) b 2
  unfold gap diagonalTerm radius Gram.margin
  constructor <;> linarith only [κl,κh]

def rate (g : ℝ) := 5/4*Gram.edge^2/g

theorem allowance {g : ℝ} (h : g ∈ Icc 0.019 0.0263) :
    0 < rate g ∧ 0.00382^2 ≤ rate g * (4*g/5 + 0.002433 - rate g/4) := by
  have p : 0 < g := lt_of_lt_of_le (by norm_num) h.1
  have L : 0.000625 ≤ rate g := by
    rw [rate,le_div_iff₀ p,Gram.edge]
    linarith only [h.2]
  have U : rate g ≤ 0.001 := by
    rw [rate,div_le_iff₀ p,Gram.edge]
    linarith only [h.1]
  have E : rate g * g = 5/4*(0.00243+0.00120)^2 := div_mul_cancel₀ _ p.ne'
  refine ⟨lt_of_lt_of_le (by norm_num) L,?_⟩
  linarith only [E,mul_nonneg (sub_nonneg.mpr L) (sub_nonneg.mpr U),L]

theorem young {x u v : ℝ} (l : 0 ≤ u) (r : 0 ≤ v) (e : x^2 ≤ u*v) :
    -(u+v) ≤ 2*x := by
  by_contra! h
  have H := pow_lt_pow_left₀ (show u+v < -(2*x) by linarith only [h])
    (add_nonneg l r) (by decide : (2:ℕ) ≠ 0)
  linarith only [H,e,sq_nonneg (u-v)]

/-- La reserva diagonal paga simultáneamente el término mixto y el cuadrático. -/
theorem pay {g w n z : ℝ} (h : g ∈ Icc 0.019 0.0263) (a : 0 ≤ w) (b : 0 ≤ n)
    (j : z^2 ≤ 0.00382^2 * ((4*n+w)*w)) :
    -(rate g*n + (4*g/5 + 0.002433)*w) ≤ z := by
  obtain ⟨p,q⟩ := allowance h
  have s := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans q) p
  have Y := young (x := z/2) (mul_nonneg p.le (show 0 ≤ n+w/4 by positivity))
    (mul_nonneg s a) (by
      linarith only [j,mul_le_mul_of_nonneg_right q (show 0 ≤ (4*n+w)*w by positivity)])
  linarith only [Y]

end Joint
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Joint
#check @gap_box
#check @allowance
#check @pay
#print axioms gap_box
#print axioms allowance
#print axioms pay
