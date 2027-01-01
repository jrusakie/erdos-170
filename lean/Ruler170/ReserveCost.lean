module

public import Ruler170.ReserveBarrier

/-! Dos tarifas suficientes con un mismo coste de fuga. La fila grande usa la descomposición propuesta por 3-1-19. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Reserve
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact



theorem rectangle {s z : ℝ} (ns : 0 ≤ s) (h : s ≤ 0.004028)
    (n : 0 ≤ z) (q : z ≤ 0.006212) :
    (0.075*s + z*0.095 + z^2*30)^2 + 0.058408*75*z*s^2 ≤
      0.008612*s^2 + 0.1197*z^2 := by
  have a := sub_nonneg.mpr h
  rcases le_total z 0.001 with l|l
  · have b := sub_nonneg.mpr l
    linarith only [mul_nonneg (mul_nonneg n ns) a, mul_nonneg (sq_nonneg z) a,
      mul_nonneg (sq_nonneg z) b, mul_nonneg (mul_nonneg (sq_nonneg z) n) b,
      sq_nonneg (0.186*s-z), sq_nonneg s, sq_nonneg z, mul_nonneg n ns]
  have b := sub_nonneg.mpr l
  have A := mul_nonneg b (sub_nonneg.mpr q)
  linarith only [mul_nonneg (mul_nonneg n ns) a, mul_nonneg (sq_nonneg z) a,
    mul_nonneg a b, a, mul_nonneg a a, mul_nonneg A (sq_nonneg z), mul_nonneg A b, A, b]

theorem narrow {s z : ℝ} (ns : 0 ≤ s) (h : s ≤ 0.00015)
    (n : 0 ≤ z) (q : z ≤ 0.006212) :
    (0.036*s + z*0.095 + z^2*30)^2 + 0.058408*500*z*s^2 ≤
      0.00277*s^2 + 0.1197*z^2 := by
  have p := mul_le_mul_of_nonneg_left h (mul_nonneg n ns)
  rcases le_total z 0.001 with l|l
  · have E : 0.036*s + z*0.095 + z^2*30 ≤ 0.036*s + z*0.125 := by
      linarith only [mul_le_mul_of_nonneg_left l n]
    linarith only [pow_le_pow_left₀ (by positivity) E 2,p,
      sq_nonneg (0.08*s-z),sq_nonneg s,sq_nonneg z,mul_nonneg n ns]
  have E : 0.036*s + z*0.095 + z^2*30 ≤ 0.036*s + z*0.282 := by
    linarith only [mul_le_mul_of_nonneg_left q n,n]
  linarith only [pow_le_pow_left₀ (by positivity) E 2,p,
    mul_le_mul_of_nonneg_left h n,mul_le_mul_of_nonneg_left l n,sq_nonneg s,sq_nonneg z,n]

def short (v : ℝ) : Prop := v ≤ Assembly.cut 358
instance (v : ℝ) : Decidable (short v) := inferInstanceAs (Decidable (v ≤ Assembly.cut 358))

def basic (v : ℝ) : ℝ := if short v then 0.15 else 0.25
def linearRate (v : ℝ) : ℝ := if short v then 500 else 75
def rootRate (v : ℝ) := if short v then 0.036*√v else 0.075*√v
def tariff (v β : ℝ) := basic v*v - linearRate v * |β| * v + 2.05*β^2

theorem pay {v β : ℝ} (h : v ∈ Ioc (0:ℝ) 0.00001622) (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + 0.1*v +
      (rootRate v + |β| * 0.095 + β^2*30)^2/0.058408 ≤ tariff v β := by
  have n := h.1.le
  have r : fee v ≤ 0.00044696 := by unfold fee; split <;> norm_num
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  unfold rootRate tariff basic linearRate
  by_cases a : short v
  · rw [ite_eq_left a,ite_eq_left a,ite_eq_left a]
    have w : √v ≤ 0.00015 := sqrt_le_iff.mpr ⟨by norm_num,
      le_trans a (by norm_num [Assembly.cut])⟩
    have e := narrow (sqrt_nonneg _) w (abs_nonneg _) b
    rw [sq_sqrt n,sq_abs] at e
    linarith only [e,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β]
  rw [ite_eq_right a,ite_eq_right a,ite_eq_right a]
  have w : √v ≤ 0.004028 := sqrt_le_iff.mpr ⟨by norm_num,h.2.trans (by norm_num)⟩
  have e := rectangle (sqrt_nonneg _) w (abs_nonneg _) b
  rw [sq_sqrt n,sq_abs] at e
  linarith only [e,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.rectangle
#check @Reserve.narrow
#check @Reserve.pay
#print axioms Reserve.rectangle
#print axioms Reserve.narrow
#print axioms Reserve.pay
