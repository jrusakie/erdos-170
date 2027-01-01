module

public import Ruler170.RawAxisLead

/-! Las dos aproximaciones en L² a los ejes escalonados. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

def V1 : ℤ :=
  545185630391695749321534679553841356424520670733153066192117350133147827079796271275257225610749801835685267119094232080840863114765345887868858998497568905640676027349017625086714976253681727339054126235091379780967536515252817817751470321952326373883634264531559677165568 * 10^232

theorem V1_eq : proxyV.mid.partner IntegerAxes.W = V1 := by decide +kernel

def V2 : ℤ :=
  923497417597581998853427660687412973942728808398436283002173354950631036320756540176130629370133452911763641812942787699433690068244069660938093578903612591941224260777482509090816 * 10^323

theorem V2_eq : proxyV.right.partner IntegerAxes.W = V2 := by decide +kernel

theorem proxyV_ok : proxyV.valid := by
  unfold Triple.valid Slice.Valid
  exact ⟨⟨by decide +kernel, by decide +kernel⟩,⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩⟩

theorem proxyV_size : Size (√dx • chosen.v - proxyV.val) 0.00011 := by
  rw [show (0.00011:ℝ) = ((110:ℕ):ℝ) / 10^6 by norm_num]
  have h := chosen.vv
  simp only [chosen,IntegerAxes.Valid.axes] at h ⊢
  refine close proxyV_ok h ?_
  rw [Triple.partner,V0_eq,V1_eq,V2_eq]
  decide +kernel

theorem directions : Directions proxyU.val proxyV.val :=
  ⟨proxyU.inside,proxyV.inside,proxyU.regular,proxyV.regular,proxyU_size,proxyV_size⟩

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.V1_eq
#check @RawPrice.V2_eq
#check @RawPrice.proxyV_size
#check @RawPrice.directions
#print axioms RawPrice.V1_eq
#print axioms RawPrice.V2_eq
#print axioms RawPrice.proxyV_size
#print axioms RawPrice.directions
