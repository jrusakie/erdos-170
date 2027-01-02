module

public import Ruler170.ReserveLinear

/-! El término sin saltos es la diferencia de dos lecturas del mismo perfil. -/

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

theorem probe_joint :
    read (mean u.law (u.U k)) u.H - read (mean u.law (u.U k)) (Borel.corr u.H u.P) +
      read (mean u.law (u.Z k)) (pair u) = ∫ s, ∫ z, (probe u).val (z+s) ∂u.law ∂k.K := by
  let T (f : Test) := (fun s : ℝ ↦ ∫ z, f.val (z+s) ∂u.law)
  have I (f : Test) (s : ℝ) : Integrable (fun z ↦ f.val (z+s)) u.law :=
    ((Borel.good f).comp (measurable_id.add measurable_const)).integrable _
  have J (f : Test) : Integrable (T f) k.K := (sums_good u.law f).integrable _
  let f := Borel.slice u.H u.W
  let g := Borel.slice (Borel.corr u.H u.P) u.W
  let h := Borel.slice (pair u) u.Y
  rw [Front.U,Front.Z,Means.exchange,Means.exchange u.law k.K u.Y,read_mean,read_mean,read_mean]
  simp_rw [slice_mean]
  rw [← integral_sub (J f) (J g),
    ← integral_add (show Integrable (fun s ↦ T f s-T g s) k.K from (J f).sub (J g)) (J h)]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only [T]
  rw [← integral_sub (I f s) (I g s),← integral_add (show Integrable
    (fun z ↦ f.val (z+s)-g.val (z+s)) u.law from (I f s).sub (I g s)) (I h s)]
  rfl

theorem smooth_eq (m : u.law.real univ = 1) :
    smoothPart u k = (∫ s, (probe u).val s ∂k.K) -
      ∫ s, ∫ z, (probe u).val (z+s) ∂u.law ∂k.K := by
  rw [← probe_joint,← probe_read,smoothPart,l_eq u k m,read_right,
    Front.P₀,Affine.minus,Front.K,← read_right u.J,Front.q,read_sub,read_sub]
  change read (u.U k) u.H - read (mean u.law (u.U k)) u.H -
      (read (u.U k) _ - read (mean u.law (u.U k)) _) +
      (read (u.Z k) (pair u) - read (mean u.law (u.Z k)) (pair u)) = _
  unfold Front.U Front.Z
  ring

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.probe_joint
#check @Reserve.smooth_eq
#print axioms Reserve.probe_joint
#print axioms Reserve.smooth_eq
