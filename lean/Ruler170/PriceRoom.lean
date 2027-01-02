module

public import Ruler170.PriceTwo

/-! Reserva para el precio de la fuerza en ambas tarifas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace Price

theorem cubic_room {z : ℝ} (l : 0.0016 ≤ z) (h : z ≤ 0.006212) :
    z*(0.12+30*z)^2 + 0.01813*z + 0.0341*0.004028 ≤ 0.14667*z := by
  have A := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h)
  have Z : 0 ≤ z := le_trans (by norm_num) l
  linarith only [A,mul_nonneg A Z,l]

theorem large_room {s z : ℝ} (ns : 0 ≤ s) (h : s ≤ 0.004028)
    (l : 0.0016 ≤ z) (q : z ≤ 0.006212) :
    (0.075*s + z*0.12 + z^2*30)^2 + 0.066368*60*z*s^2 ≤
      0.009454*s^2 + 0.14667*z^2 := by
  have n : 0 ≤ z := le_trans (by norm_num) l
  have E := mul_le_mul_of_nonneg_left (cubic_room l q) n
  linarith only [E,mul_le_mul_of_nonneg_left h (mul_nonneg n ns),
    mul_le_mul_of_nonneg_left h (sq_nonneg z),mul_le_mul_of_nonneg_left h n,
    sq_nonneg s,sq_nonneg z,n,mul_nonneg ns n]

theorem full_room {v β : ℝ} (n : 0 ≤ v) (h : v ≤ 0.00001622) (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + 0.1*v + (0.075*√v + |β| * 0.12 + β^2*30)^2/0.066368 ≤
      0.245*v - 60*|β| * v + 2.21*β^2 := by
  have a : √v ≤ 0.004028 := sqrt_le_iff.mpr ⟨by norm_num,h.trans (by norm_num)⟩
  have g : (0.075*√v + |β| * 0.12 + |β|^2*30)^2 + 0.066368*60*|β| * (√v)^2 ≤
      0.009454*(√v)^2 + 0.14667*|β|^2 := by
    rcases le_total |β| 0.0016 with l|l
    · have z := abs_nonneg β
      have m : 0.075*√v + |β| * 0.12 + |β|^2*30 ≤ 0.075*√v + |β| * 0.13 + |β|^2*25 := by
        linarith only [mul_le_mul_of_nonneg_left l z,z]
      exact (add_le_add_left (pow_le_pow_left₀ (by positivity) m 2) _).trans
        (small_beta (sqrt_nonneg _) a z l)
    exact large_room (sqrt_nonneg _) a l b
  rw [sq_sqrt n,sq_abs] at g
  have r : fee v ≤ 0.00044696 := by unfold fee; split <;> norm_num
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [g,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β]

theorem room {B : Source} {u : Front} {k : Tilt} {p : Profiles k}
    (d : Domain B u) (h : u.V ∈ Ioc (0:ℝ) 0.00001622)
    (q : u.Charges p (ell u.V) 0.12 30)
    (pay : minimum u.V u.β ≤ u.available k) : Bill u p (leakage u.V) := by
  have b : |u.β| ≤ 0.006212 := abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩
  unfold minimum at pay
  unfold ell at q
  unfold leakage
  by_cases a : u.V ≤ Assembly.cut 20000
  · rw [ite_eq_left a] at pay q ⊢
    exact q.tiny d h.1.le a (by positivity) (by norm_num) (by norm_num) le_rfl
      (by linarith only [b]) pay
  rw [ite_eq_right a] at pay q ⊢
  exact q.sufficient d (by positivity) (by norm_num) (by norm_num)
    ((full_room h.1.le h.2 b).trans pay)

end Price

end Ruler170.Affine
open Ruler170.Affine
#check @Price.full_room
#check @Price.room
#print axioms Price.full_room
#print axioms Price.room
