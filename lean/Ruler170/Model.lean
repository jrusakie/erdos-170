module

public import Ruler170.SmoothedTests

/-!
# Realizing the terms of Appendix D

This file fixes the signed measures, the cross-correlation, its bilinear
pairing and the linear forms. Their values are no longer free parameters.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Smoothed
open Ruler170.Dual Identity Identity.Terms

variable {s : Setting} (u : Smoothed s)

def terms : Terms X where
  a := s.a
  β := s.β
  γ := s.γ
  o := origin
  h := s.H
  p := s.P
  G := s.G
  d := s.R
  e := s.E
  P₀ := corr s.H s.H - s.K (corr s.H s.H)
  P₁ := s.K s.S + s.A^2 • s.KK
  k := s.K
  c := corr
  N := u.N
  r := u.r
  r₂ := u.r₂
  q := u.q
  l := u.l
  L := read u.L
  Y := read u.Y
  symm := form_symmetric u.even
  atZero := u.at_zero
  qZero := u.q_zero
  first := u.balance

theorem atom : u.terms.A = s.A := by
  change s.a+(s.β-s.γ) = s.A
  unfold Setting.A Setting.β Setting.γ Split.shift
  ring

theorem measure : u.terms.u = s.U := by
  change s.H + s.β • s.P + s.R = s.U
  rw [s.deviation]
  exact @add_sub_cancel X _ _ _

theorem delta : u.terms.Δ = s.T - s.H := by
  change s.G + (s.β • s.P + s.R) + s.E = s.T - s.H
  rw [s.deviation,s.T_sum]
  abel

theorem tail : u.terms.h+u.terms.Δ = s.T := by
  rw [u.delta]
  exact @add_sub_cancel X _ _ _

theorem ref : u.terms.ref = s.F := rfl
theorem test : u.terms.w = read u.W := form_origin _
theorem g_pair : u.terms.g = read u.g := u.read_g

theorem w₂ (x : X) : u.terms.w₂ x = read u.W (s.K x) := by
  change u.terms.w x - (read u.W x - read u.W (s.K x)) = _
  rw [u.test,sub_sub_cancel]

theorem reverse : u.terms.g (u.terms.k (flip u.terms.Δ)) = 0 := by
  rw [u.delta]
  change u.linear (s.K (flip (s.T-s.H))) = 0
  have E := _root_.map_sub (u.linear.comp (s.K.comp flip)) s.T s.H
  simp only [LinearMap.comp_apply] at E
  rw [E,u.negative_T,u.negative_h,sub_zero]

theorem residual : u.terms.residual flip interval s.KK = s.K (lift (slack s.μ)) := by
  rw [Terms.residual,u.atom,u.tail]
  exact s.residual

theorem reference :
    interval = u.terms.a • (u.terms.h + flip u.terms.h) +
      u.terms.c u.terms.h u.terms.h - s.S := by
  change interval = s.a • (s.H + flip s.H) + corr s.H s.H - s.S
  rw [Setting.S]
  exact (@sub_sub_cancel X _ _ _).symm

theorem mass_direct : total u.terms.ν = s.J := by
  change total (s.β • (origin + s.P) + (s.G - s.γ • origin) + s.R + s.E) = s.J
  rw [total.map_add,total.map_add,total.map_add,total.map_smul,total.map_add,
    _root_.map_sub total s.G (s.γ • origin),total.map_smul,s.total_P,s.total_G,
    s.total_E,s.total_R,mass_origin,s.mass]
  simp only [smul_eq_mul]
  ring

theorem derivative : s.J = u.terms.r u.terms.ν + u.terms.N u.terms.ref u.terms.ν := by
  change s.J = total u.terms.ν - u.N s.F u.terms.ν + u.N s.F u.terms.ν
  rw [u.mass_direct,sub_add_cancel]

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.derivative
#print axioms Ruler170.Borel.Smoothed.residual
