module

public import Ruler170.NearResult

/-! Separación exacta de la deuda como medida afín, antes de tomar su parte negativa. -/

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



def cutMap (b : ℝ) : Test →ₗ[ℝ] X where
  toFun := density b
  map_add' f g := by
    refine Eq.trans ?_ (signed_add (cut_int b f) (cut_int b g))
    have L : (Icc b 1).indicator (f+g).val =
        (Icc b 1).indicator f.val + (Icc b 1).indicator g.val := by
      funext x
      by_cases a : x ∈ Icc b 1 <;> simp [a]
    unfold density
    generalize_proofs
    simp only [L]
  map_smul' c f := by
    refine Eq.trans ?_ (signed_smul (cut_int b f) c)
    have L : (Icc b 1).indicator (c • f).val = c • (Icc b 1).indicator f.val := by
      funext x
      by_cases a : x ∈ Icc b 1 <;> simp [a]
    unfold density
    generalize_proofs
    simp only [L]

theorem cost_read (b : ℝ) (k : Tilt) (m : X) (f : Test) :
    read f (Affine.cost b k m) = read (mean k.H (acting b f)) m :=
  (read_right (lift k.H) (acting b f) m).symm

def priceMap (b : ℝ) (k : Tilt) : X →ₗ[ℝ] X where
  toFun := Affine.cost b k
  map_add' m n := by
    apply detect
    intro f
    rw [cost_read,Affine.add,Affine.add,cost_read,cost_read]
  map_smul' a m := by
    apply detect
    intro f
    change read f (Affine.cost b k (a • m)) = read f (a • Affine.cost b k m)
    rw [cost_read,Affine.scale,Affine.scale,cost_read]

def fixedDebt (u : Front) (k : Tilt) :=
  density u.b (u.r₂ k) + Affine.cost u.b k u.P₁

def lowerSlope (u : Front) (k : Tilt) := u.response k - mean k.K u.loA
def upperSlope (u : Front) := u.ρ - signed _ u.hiA_int
def slopeDebt (u : Front) (k : Tilt) :=
  density u.b (lowerSlope u k) + Affine.cost u.b k (upperSlope u)

theorem split_debt (u : Front) (k : Tilt) :
    u.debt k = fixedDebt u k + u.β • slopeDebt u k := by
  change cutMap u.b (u.r₂ k + u.β • u.response k) +
    priceMap u.b k (u.P₁ + u.β • u.ρ) -
    u.β • (cutMap u.b (mean k.K u.loA) + priceMap u.b k (signed _ u.hiA_int)) =
    cutMap u.b (u.r₂ k) + priceMap u.b k u.P₁ + u.β •
    (cutMap u.b (u.response k - mean k.K u.loA) + priceMap u.b k (u.ρ - signed _ u.hiA_int))
  rw [map_add,map_smul,map_add,map_smul,_root_.map_sub (cutMap u.b),
    _root_.map_sub (priceMap u.b k) u.ρ (signed _ u.hiA_int),smul_add,smul_add,
    smul_sub,smul_sub]
  abel

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.cutMap
#check @Reserve.priceMap
#check @Reserve.split_debt
#print axioms Reserve.cutMap
#print axioms Reserve.priceMap
#print axioms Reserve.split_debt
