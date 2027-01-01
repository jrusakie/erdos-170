module

public import Ruler170.AffineSymmetry

/-!
# Exact simplifications of both averaging operations at the atom
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

namespace AtZero

theorem W (u : Front) : u.U Zero.tilt = u.W := mean_at_zero _
theorem Y (u : Front) : u.Z Zero.tilt = u.Y := mean_at_zero _

variable {B : Source} {u : Front} (d : Domain B u) (h : u.V = 0)
include d h

theorem atom : u.J = Borel.origin := by
  apply detect
  intro f
  rw [Front.J,evaluate,at_origin]
  have E : f.val =ᵐ[u.law] fun _ ↦ f.val 0 := by
    filter_upwards [d.point h] with z hz
    rw [hz]
  rw [integral_congr_ae E,integral_const,smul_eq_mul,d.mass,one_mul]

theorem K (x : X) : u.K x = x := by rw [Front.K,atom d h,origin_left]
theorem KK : u.KK = Borel.origin := by rw [Front.KK,K d h,atom d h]
theorem rho : u.ρ = tangent u := by rw [Front.ρ,K d h,tangent]

theorem simple (f : Test) : right u.J f = f := d.flat h f

theorem q (k : Tilt) : u.q k = 0 := by rw [Front.q,simple d h,sub_self]
theorem l (k : Tilt) : u.l k = 0 := by
  rw [Front.l,Front.r₂,simple d h,q d h,smul_zero,sub_zero,sub_self]
theorem P₀ : u.P₀ = 0 := by
  apply detect
  intro f
  rw [Front.P₀,K d h,minus,sub_self,(read f).map_zero]

theorem P₁ (f : Test) (a : ∀ x, x < u.b → f.val x = 0) : read f u.P₁ = 0 := by
  rw [Front.P₁,K d h,KK d h,add,scale,slack d f a,at_origin,a 0 (start d),mul_zero,add_zero]

theorem zeroA (k : Tilt) : u.pairA.charge u.b k = 0 := by
  have E : u.loA = 0 := by rw [Front.loA,d.flat h,sub_self]
  have F : u.hiA = 0 := by rw [Front.hiA,d.flat h,sub_self]
  have H : signed _ u.hiA_int = 0 := by
    apply detect
    intro f
    rw [signed_read,(read f).map_zero]
    simp [F]
  change density _ (mean k.K u.loA) + cost _ _ (signed _ u.hiA_int) = _
  rw [E,H]
  apply detect
  intro f
  rw [add,density,signed_read,cost,(corr _).map_zero,(read f).map_zero]
  have G : mean k.K 0 = 0 := (Borel.slice (lift k.K)).map_zero
  have L : read f (weighted u.b 0) = 0 := (read (acting _ _)).map_zero
  rw [G,L]
  simp

end AtZero
end Ruler170.Affine
#print axioms Ruler170.Affine.AtZero.zeroA
