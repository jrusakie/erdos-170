module

public import Ruler170.RigidBalance

/-! Una medida de masa exacta en la caja local coincide con el perfil.
El argumento usa igualdad de medidas en la cola e incluye el caso singular. -/

@[expose] public section
open Real MeasureTheory Measure Set Filter
noncomputable section

namespace Ruler170.Affine.Spill.Reserve
open Ruler170.Borel Ruler170.Reduction Ruler170.Localization.Drift

theorem vanishing (s : Setting) (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ)
    (e : s.μ.real (Icc 0 1) = s.m) :
    s.V = 0 ∧ s.β = 0 ∧ s.z = 0 ∧ Dual.Unsmoothed s.a s.b s.h s.μ 0 := by
  obtain ⟨k,pt,t⟩ := local_margin s g d
  rw [Setting.J,sub_eq_zero.mpr e,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] at t
  have v : 0 ≤ s.V := Windows.variance_nonneg s.μ
  have q := s.norm_nonneg k
  have mp : 0 < 2*s.m := mul_pos (by norm_num) (mass_pos s.sol.1.profile)
  have z := div_nonneg (sq_nonneg s.z) mp.le
  have nv : s.V = 0 := by linarith only [v,q,z,t,sq_nonneg s.β]
  have nb : s.β^2 = 0 := by linarith only [v,q,z,t,sq_nonneg s.β]
  have nq : s.energy k = 0 := by linarith only [v,q,z,t,nb]
  have nz : s.z^2/(2*s.m) = 0 := by linarith only [nv,nq,z,t,nb]
  have sz : Stationary.size s.p ≤ 3 :=
    (Enclose.verified_residuals.narrow.toTables.variation_size s.sol.1 s.slope).trans (by norm_num)
  exact ⟨nv,sq_eq_zero_iff.mp nb,sq_eq_zero_iff.mp ((div_eq_zero_iff.mp nz).resolve_right mp.ne'),
    nq ▸ s.unsmoothed sz (pt nv)⟩

theorem rigid_tail (s : Setting) (g : Capped s.μ) (d : LocalBounds s.a s.b s.μ)
    (e : s.μ.real (Icc 0 1) = s.m) : s.μ = Profile.measure s.a s.h := by
  have P := s.sol.1.profile
  obtain ⟨nv,nb,nz,raw⟩ := vanishing s g d e
  have pt := point_cluster g.feasible s.small nv
  have hb : 1/20 ≤ s.b := le_trans (by norm_num) (support_start s)
  let : IsFiniteMeasure (Profile.measure s.a s.h) := P.finite
  apply P.tail_rigidity g.feasible _ e.le
  ext U hU
  rw [restrict_apply hU,restrict_apply hU]
  have a := Dual.discrepancy P hb s.small pt raw (hU.inter measurableSet_Icc) inter_subset_right
  change |_ - _| ≤ 3*|s.β| + 5*√0 + |s.z| at a
  rw [nb,nz,abs_zero,sqrt_zero,mul_zero,mul_zero,add_zero,add_zero] at a
  have u := sub_eq_zero.mp (abs_nonpos_iff.mp a)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top s.μ _)
    (measure_ne_top (Profile.measure s.a s.h) _)).mp u

#check @rigid_tail
#print axioms vanishing
#print axioms rigid_tail
end Ruler170.Affine.Spill.Reserve
