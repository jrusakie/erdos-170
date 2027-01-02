module

public import Ruler170.ValueSmall

/-! Una tarifa común independiente de los siete tramos de la prueba de estabilidad. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

/-- El término cruzado se paga una sola vez tras reunir las tres normas. -/
theorem flat_price {v β : ℝ} (n : 0 ≤ v) (h : v ≤ 0.0000163)
    (b : |β| ≤ 0.006212) :
    5.70 * fee v * v + 0.1*v + (0.075*√v+|β| * (4*√v)+β^2*25)^2/0.066368 ≤
      0.245*v - 60*|β| *v + 2.21*β^2 := by
  have sm : √v ≤ 0.004038 := sqrt_le_iff.mpr ⟨by norm_num,h.trans (by norm_num)⟩
  have c : 4*√v + |β| * 25 ≤ 0.172 := by linarith only [sm,b]
  have q := mul_le_mul_of_nonneg_left c (abs_nonneg β)
  rw [mul_add,← mul_assoc |β| |β|,← sq,sq_abs] at q
  have B : 0.075*√v+|β| * (4*√v)+β^2*25 ≤ 0.075*√v + 0.172*|β| := by
    linarith only [q]
  have s := pow_le_pow_left₀ (by positivity) B 2
  have t := mul_le_mul_of_nonneg_right (show 60*√v ≤ 0.243 by linarith only [sm])
    (mul_nonneg (abs_nonneg β) (sqrt_nonneg v))
  have a : 60*|β| *v ≤ 0.243*|β| *√v := by
    rw [show 60*|β| *v = 60*√v*(|β| * √v) by
      rw [← sq_sqrt n]; simp only [sqrt_sq (sqrt_nonneg _)]; ring,mul_assoc (0.243:ℝ)]
    exact t
  have r : fee v ≤ 0.00044696 := by unfold fee; split <;> norm_num
  have z := sq_nonneg (0.18*√v - |β|)
  rw [sub_sq,mul_pow,sq_sqrt n,sq_abs] at z
  rw [add_sq (0.075*√v) (0.172*|β|),mul_pow,mul_pow (0.172:ℝ),sq_sqrt n,sq_abs] at s
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [s,z,a,mul_le_mul_of_nonneg_right r n,n,sq_nonneg β]

theorem Front.Charges.flat {B : Source} {u : Front} {k : Tilt} {p : Profiles k}
    (d : Domain B u) (n : 0 ≤ u.V) (h : u.V ≤ 0.0000163)
    (q : u.Charges p (0.075*√u.V) (4*√u.V) 25)
    (pay : 0.245*u.V - 60*|u.β| * u.V + 2.21*u.β^2 ≤ u.available k) :
    Bill u p (0.1*u.V) := by
  have c : |u.β| ≤ 0.006212 := abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩
  exact q.sufficient d (by positivity) (by positivity) (by norm_num) ((flat_price n h c).trans pay)

end Ruler170.Affine
open Ruler170.Affine
#check @flat_price
#check @Front.Charges.flat
#print axioms flat_price
#print axioms Front.Charges.flat
