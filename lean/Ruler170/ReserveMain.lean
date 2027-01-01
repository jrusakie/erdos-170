module

public import Ruler170.ReserveLoss

/-! Cancelación algebraica de los dos emparejamientos lineales de la adjunta. -/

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



theorem supported_read {f : Test} {b : ℝ} (p : Stationary.Piece b f.val) (g : Test) :
    read f (density b g) = read g (signed f.val p.integrable) := by
  rw [density,signed_read,signed_read]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (Icc b 1).indicator g.val x * f.val x = f.val x * g.val x
  by_cases a : x ∈ Icc b 1
  · rw [indicator_of_mem a,mul_comm]
  rw [p.off _ a,mul_zero,zero_mul]

variable (u : Front) (k : Tilt)

def doubleMean := mean u.law (u.U k)
def pair := Borel.corr u.H u.H
def joint := pair u + (1/2:ℝ) • Borel.interval
def charged := read u.hT (Affine.cost u.b k u.P₁)
def mainPart := u.TW k - read (u.r₂ k) u.H

theorem free_split : free u k = mainPart u k + u.KKterm k - charged u k := by
  rw [free,mainPart,charged,fixedDebt,Affine.add,supported_read (f := u.hT) u.primal]
  change u.TW k + u.KKterm k - (read (u.r₂ k) u.H + _) = _
  ring

theorem r_average (m : u.law.real univ = 1) :
    u.r₂ k = fixed 1 - right u.F (doubleMean u k) := by
  change mean u.law (fixed 1 - right u.F (u.U k)) = _
  rw [doubleMean,Means.sub,Switch.const u.law m,Switch.swap]

theorem r_read (m : u.law.real univ = 1) :
    read (u.r₂ k) u.H = read (fixed 1) u.H - u.a*read (doubleMean u k) u.H -
      read (doubleMean u k) (pair u) := by
  rw [r_average u k m,Front.F,Switch.plus,Switch.smul,Switch.zero,read_sub,read_add,
    read_smul,read_right,pair]
  ring

theorem main_algebra (m : u.law.real univ = 1) (v : rev (doubleMean u k) = doubleMean u k) :
    mainPart u k = read (doubleMean u k) (joint u)
      - read (u.U k) (pair u)/2 - read (fixed 1) u.H := by
  have E : u.q k = u.U k - doubleMean u k := rfl
  rw [mainPart,r_read u k m,Front.TW,E,read_sub,Front.S,joint,pair]
  simp only [Affine.minus,Affine.add,Affine.scale,reverse_read,v]
  ring

variable {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem averaged :
    mainPart u k = read (doubleMean u k) (joint u)
      - read (u.U k) (pair u)/2 - read (fixed 1) u.H := by
  apply main_algebra _ _ d.mass
  rw [doubleMean,← Means.reflect _ _ d.even,Front.U,rev_eq (k.even _ (extended d).even)]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.free_split
#check @Reserve.r_read
#check @Reserve.main_algebra
#check @Reserve.averaged
#print axioms Reserve.free_split
#print axioms Reserve.r_read
#print axioms Reserve.main_algebra
#print axioms Reserve.averaged
