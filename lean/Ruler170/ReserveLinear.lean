module

public import Ruler170.ReserveHigher

/-! Cancelaciones y separación de los términos dependientes de la medida inclinada. -/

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



open Gap

variable (u : Front) (k : Tilt)

def probe := Borel.slice u.H u.W - Borel.slice (Borel.corr u.H u.P) u.W +
  Borel.slice (pair u) u.Y

def smoothPart := read (u.q k) u.H - read (u.l k) u.P + read (u.Z k) u.P₀

def displacement := read (u.r k) Borel.origin + read (u.Z k) (u.K u.S) -
    read (mean k.K (lowWave u)) u.H

def lawDouble := u.A^2 * read (u.Z k - mean k.H (acting u.b u.pT)) u.KK

def tilted := -read u.hT (Affine.cost u.b k (upperSlope u)) -
  read (mean k.H (acting u.b u.pT)) (u.K u.S)

theorem linear_split :
    first u k = smoothPart u k + displacement u k + tilted u k + lawDouble u k := by
  rw [first,smoothPart,displacement,tilted,lawDouble,Affine.add (u.Z k),
    slopeDebt,fixedDebt,Affine.add u.hT,Affine.add u.pT,supported_read (f := u.pT) u.slope,
    supported_read (f := u.hT) u.primal,lower_eq,cost_read u.b k u.P₁,read_sub,
    Front.P₁,Affine.add,Affine.add,Affine.scale,Affine.scale]
  change _ - (read (mean k.K (lowWave u)) u.H + _) - (read (u.r₂ k) u.P + _) = _
  ring

theorem l_eq (m : u.law.real univ = 1) : u.l k = right u.H (u.q k) := by
  rw [Front.l,r_average u k m,Front.r,Front.F,Switch.plus,Switch.plus,
    Switch.smul,Switch.smul,Switch.zero,Switch.zero]
  have E : u.q k = u.U k - doubleMean u k := rfl
  rw [E,smul_sub]
  have h (f g : Test) : right u.H (f-g) = right u.H f - right u.H g :=
    (Borel.slice u.H).map_sub (rev f) (rev g)
  rw [h]
  abel

theorem probe_read (μ : Measure ℝ) [IsFiniteMeasure μ] :
    read (mean μ u.W) u.H - read (mean μ u.W) (Borel.corr u.H u.P) +
      read (mean μ u.Y) (pair u) = ∫ s, (probe u).val s ∂μ := by
  rw [read_mean,read_mean,read_mean,probe]
  simp only [add_val,sub_val]
  rw [integral_add (show Integrable (fun s ↦ (Borel.slice u.H u.W).val s -
    (Borel.slice (Borel.corr u.H u.P) u.W).val s) μ from
      ((Borel.good _).integrable _).sub ((Borel.good _).integrable _))
    ((Borel.good _).integrable _),integral_sub ((Borel.good _).integrable _) ((Borel.good _).integrable _)]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.linear_split
#check @Reserve.l_eq
#check @Reserve.probe_read
#print axioms Reserve.linear_split
#print axioms Reserve.l_eq
#print axioms Reserve.probe_read
