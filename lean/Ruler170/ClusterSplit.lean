module

public import Ruler170.Energy
public import Ruler170.ClusterCosts

/-!
# Four concrete terms in the identity on the original measures

No free variable is used to split a response into two scalar parts. One
bound treats the whole response together with the linear part of Lrho.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual Identity Identity.Terms Reduction

theorem Setting.shift_cap (s : Setting) (d : Localization.Data s.a s.b s.μ)
    (l : 0.62660077360 ≤ s.a) : |s.β| ≤ 0.006212 := by
  unfold Setting.β Split.shift
  exact abs_le.mpr ⟨by linarith only [d.diff_lo,d.gap_lo],by linarith only [l,d.total]⟩

theorem Setting.grant_eq (s : Setting) : Cluster.grant s.V s.β = s.floor := by
  unfold Cluster.grant Cluster.pay Setting.floor
  split_ifs <;> rfl

namespace Smoothed
variable {s : Setting} (u : Smoothed s)

def core :=
  let t := u.terms
  t.TW flip interval s.S + t.KK s.KK + t.r₂ t.D + t.response +
    t.L t.P₁ + t.A₁ + t.B₂ + t.β*t.L t.ρ

def force := u.terms.L u.terms.U₂ + u.terms.Y u.terms.Rd₂
def quadratic := u.terms.Q + s.v^2/(2*s.m)

theorem cluster_sum :
    u.B = u.core+u.terms.ell+s.β^2*u.force+u.quadratic := by
  have E : u.terms.β = s.β := rfl
  simp only [B,core,force,quadratic,cluster,Lrho,KYD,E]
  ring

def Parts (q x y : ℝ) :=
  Cluster.Inputs s.V s.β q x y u.core u.terms.ell u.force u.quadratic

theorem cluster_bound (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a)
    {q x y : ℝ} (z : 0 ≤ q) (H : u.Parts q x y) :
    s.floor+(0.041-0.0158)*q+x+0.25*y ≤ u.B := by
  have a : 0 ≤ s.V := Windows.variance_nonneg _
  have b : s.V ≤ 0.0000163 := d.var_le.trans (by norm_num)
  rw [← s.grant_eq,u.cluster_sum]
  exact Cluster.payout a b (s.shift_cap d l) z H

end Smoothed
end Ruler170.Borel
#print axioms Ruler170.Borel.Smoothed.cluster_bound
