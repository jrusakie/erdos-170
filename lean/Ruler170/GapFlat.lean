module

public import Ruler170.GapTilt

/-! Extremo constante de la densidad y de su variación. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

theorem far_zero {b t : ℝ} {f g : ℝ → ℝ} (a : Stationary.Piece b f)
    (c : Stationary.Piece b g) (ht : 1-b < t) : Stationary.corr f g t = 0 := by
  have E : (fun x ↦ f x * g (x+t)) = fun _ ↦ 0 := by
    funext x
    rcases lt_or_ge x b with h|h
    · rw [a.off x (fun H ↦ h.not_ge H.1),zero_mul]
    rw [c.off (x+t) (fun H ↦ (by linarith only [ht,h] : 1 < x+t).not_ge H.2),mul_zero]
  rw [Stationary.corr,E,integral_zero]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem flat {x : ℝ} (h : x ∈ Ioc (1-u.b) 1) :
    u.shape.val x = 1/u.a - u.β/u.a^2 := by
  obtain ⟨w,S⟩ := d.stationary
  have hx : x ∈ Icc u.b 1 := ⟨by linarith only [h.1,(begin_bound d).2],h.2⟩
  have a : u.a * u.h x + Stationary.corr u.h u.h x = 1 := S.1.eqn _ hx
  have b := d.variation.eqn _ hx
  rw [far_zero u.primal u.primal h.1,add_zero] at a
  rw [Stationary.linear,far_zero u.primal u.slope h.1,far_zero u.slope u.primal h.1,
    add_zero,add_zero] at b
  have l : 0 < u.a := lt_of_lt_of_le (by norm_num) (atom_band d).1
  change u.h x + u.β*u.p x = _
  field_simp
  linear_combination u.a*a + u.β*(u.a*b - a)

theorem one_shape : u.shape.val 1 ∈ Icc (0:ℝ) 1.609 := by
  obtain ⟨a,b⟩ := atom_band d
  have l : 0 < u.a := lt_of_lt_of_le (by norm_num) a
  rw [flat d ⟨by linarith only [(begin_bound d).1],le_rfl⟩]
  constructor
  · field_simp
    linarith only [a,d.limits.2]
  field_simp
  linarith only [d.limits.1,b,pow_le_pow_left₀ (by norm_num) a 2]

theorem missing_one : 1/u.A - u.shape.val 1 ≤ 0.01134 := by
  have a := (atom_band d).1
  have l : 0 < u.a := lt_of_lt_of_le (by norm_num) a
  have m : 0 < u.A := lt_of_lt_of_le (by norm_num) d.A.1
  have D : |u.A-u.a| ≤ 0.004679 := abs_le.mpr
    ⟨by linarith only [d.A.1,(atom_band d).2],by linarith only [d.A.2,a]⟩
  have r := pow_le_pow_left₀ (abs_nonneg _) D 2
  rw [sq_abs] at r
  rw [flat d ⟨by linarith only [(begin_bound d).1],le_rfl⟩,d.shift,
    show 1/u.A - (1/u.a - (u.A+u.γ-u.a)/u.a^2) =
      (u.γ + (u.A-u.a)^2/u.A) / u.a^2 by field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  have e : (u.A-u.a)^2 / u.A ≤ 0.004679^2 / 0.621922 :=
    div_le_div₀ (by norm_num) r (by norm_num) d.A.1
  linarith only [d.gap.2,e,pow_le_pow_left₀ (by norm_num) a 2]

theorem weight_one {x : ℝ} (h : x ≤ 1) : Borel.weight u.b x ≤ 1.583 := by
  have e := (exp_le_exp.mpr (show -4*u.b ≤ -4*0.16019 by
    linarith only [(begin_bound d).1])).trans Wide.br16019.down.2
  have r := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))).trans
    Wide.br10000.up.2
  rw [Borel.weight,show 4*(x-u.b)=4*x+ -4*u.b by ring,exp_add]
  linarith only [mul_le_mul r e (exp_pos _).le (by norm_num)]

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.flat
#check @Gap.one_shape
#check @Gap.missing_one
#check @Gap.weight_one
#print axioms Gap.flat
#print axioms Gap.one_shape
#print axioms Gap.missing_one
#print axioms Gap.weight_one
