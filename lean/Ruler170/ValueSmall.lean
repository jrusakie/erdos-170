module

public import Ruler170.ValuePrices

/-! Margen uniforme cuando la varianza se aproxima a cero. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Assembly

theorem tiny_square {v a : ℝ} (n : 0 ≤ v) (h : v ≤ Assembly.cut 20000) :
    (0.025*√v + 0.312*a)^2 ≤ 0.0025*v + 0.129792*a^2 ∧
    5831*a*v ≤ 0.00031*v + 0.2*a^2 := by
  constructor
  · have H := sq_nonneg (0.075*√v-0.312*a)
    rw [sub_sq,mul_pow,sq_sqrt n] at H
    rw [add_sq,mul_pow,sq_sqrt n]
    linarith only [H]
  have z : v ≤ 0.0000000000072 := h.trans (by norm_num [Assembly.cut])
  linarith only [sq_nonneg (0.4*a-5831*v),mul_le_mul_of_nonneg_right z n,n]

theorem tiny_price {v β l a f : ℝ} (n : 0 ≤ v) (h : v ≤ Assembly.cut 20000)
    (nl : 0 ≤ l) (na : 0 ≤ a) (nf : 0 ≤ f)
    (e : l ≤ 0.025*√v) (c : a + |β| * f ≤ 0.312) :
    5.70 * fee v * v + 0.01*v + (l+|β| * a+β^2*f)^2/0.066368 ≤
      v/20 - 5831*|β| *v + 2.21*β^2 := by
  have sm : v < Assembly.cut 358 := h.trans_lt endpoints.2.2.2.1
  rw [fee,ite_eq_right sm.not_ge]
  have q := mul_le_mul_of_nonneg_left c (abs_nonneg β)
  rw [mul_add,← mul_assoc,← sq,sq_abs] at q
  have bound : l + |β| * a + β^2*f ≤ 0.025 * √v + 0.312*|β| := by
    linarith only [q,e]
  have s := pow_le_pow_left₀ (by positivity) bound 2
  obtain ⟨u,t⟩ := tiny_square (a := |β|) n h
  rw [sq_abs] at u t
  rw [← le_sub_iff_add_le',div_le_iff₀ (by norm_num)]
  linarith only [s,u,t,n,sq_nonneg β]

theorem Front.Charges.tiny {B : Source} {u : Front} {k : Tilt} {p : Profiles k}
    {l a f : ℝ} (d : Domain B u) (n : 0 ≤ u.V) (h : u.V ≤ Assembly.cut 20000)
    (q : u.Charges p l a f) (nl : 0 ≤ l) (na : 0 ≤ a) (nf : 0 ≤ f)
    (e : l ≤ 0.025*√u.V) (c : a + |u.β| * f ≤ 0.312)
    (pay : u.V/20 - 5831*|u.β| * u.V + 2.21*u.β^2 ≤ u.available k) :
    Bill u p (0.01*u.V) :=
  q.sufficient d nl na nf ((tiny_price n h nl na nf e c).trans pay)

theorem Front.Charges.uniform {B : Source} {u : Front} {k : Tilt} {p : Profiles k}
    (d : Domain B u) (n : 0 ≤ u.V) (h : u.V ≤ Assembly.cut 20000)
    (q : u.Charges p (0.025*√u.V) 0.0138 48)
    (pay : u.V/20 - 5831*|u.β| * u.V + 2.21*u.β^2 ≤ u.available k) :
    Bill u p (0.01*u.V) := by
  have c : |u.β| ≤ 0.006212 := abs_le.mpr ⟨by linarith only [d.limits.1],d.limits.2⟩
  exact q.tiny d n h (by positivity) (by norm_num) (by norm_num) le_rfl
    (by linarith only [c]) pay

end Ruler170.Affine
open Ruler170.Affine
#check @tiny_price
#check @Front.Charges.uniform
#print axioms tiny_price
#print axioms Front.Charges.uniform
