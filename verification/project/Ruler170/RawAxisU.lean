module

public import Ruler170.RawAxisFirst

/-! Distancia del eje X a los tres polinomios. -/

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

def U1 : ℤ :=
  11951184720723200381666022646339186214959479229814931571750515986758258257603023331336311659902382724859598020734427528124591690241625100717739457288226003872257573998426406467510588314458691874985924916489817346312936111802724985979602662505634761988970827890222927904768 * 10^234

theorem U1_eq : proxyU.mid.partner IntegerAxes.X = U1 := by decide +kernel

def U2 : ℤ :=
  6385529895952036133957453877289883330409107897471349721334011366020660438417597270207536676063343814918520590636204879990330188089506997604853085355866084645338293874208312429379584 * 10^323

theorem U2_eq : proxyU.right.partner IntegerAxes.X = U2 := by decide +kernel

theorem proxyU_ok : proxyU.valid := by
  unfold Triple.valid Slice.Valid
  exact ⟨⟨by decide +kernel, by decide +kernel⟩,⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩⟩

theorem proxyU_size : Size (√dx • chosen.u - proxyU.val) 0.00004 := by
  rw [show (0.00004:ℝ) = ((40:ℕ):ℝ) / 10^6 by norm_num]
  have h := chosen.uu
  simp only [chosen,IntegerAxes.Valid.axes] at h ⊢
  refine close proxyU_ok h ?_
  rw [Triple.partner,U0_eq,U1_eq,U2_eq]
  decide +kernel

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.U1_eq
#check @RawPrice.U2_eq
#check @RawPrice.proxyU_size
#print axioms RawPrice.U1_eq
#print axioms RawPrice.U2_eq
#print axioms RawPrice.proxyU_size
