module

public import Ruler170.ReservePolar

/-! Separación del término regular en dos funciones centradas, antes de redondear. -/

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

def solo (u : Front) : Test :=
  probe u - fixed ((probe u).val 0) + fixed 1 - Borel.slice u.H u.W

def together (u : Front) : Test :=
  fixed ((probe u).val 0) - probe u

def changeD (u : Front) (t : ℝ) := u.a * (tangentD (-t) - tangentD 0)

def dropD (t : ℝ) := 1 - fixedD 0 t

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem separate (k : Tilt) :
    smoothPart u k + read (u.r k) Borel.origin =
      (∫ s, (solo u).val s ∂k.K) + ∫ s, ∫ z, (together u).val (z+s) ∂u.law ∂k.K := by
  have E (s : ℝ) :
      (∫ z, (together u).val (z+s) ∂u.law) = (probe u).val 0 -
        ∫ z, (probe u).val (z+s) ∂u.law := by
    have H : Good (fun z ↦ (probe u).val (z+s)) :=
      (Borel.good _).comp (measurable_id.add measurable_const)
    simp only [together,sub_val,fixed_val]
    rw [integral_sub (integrable_const _) (H.integrable _),integral_const,d.mass,one_smul]
  rw [smooth_eq u k d.mass,origin_eq d]
  simp_rw [E]
  rw [integral_sub (integrable_const _) ((sums_good u.law (probe u)).integrable _)]
  have F : Integrable (fun s ↦ (probe u).val s - (probe u).val 0) k.K :=
    ((Borel.good _).integrable _).sub (integrable_const _)
  have F' : Integrable (fun s ↦ (probe u).val s - (probe u).val 0 + 1) k.K :=
    F.add (integrable_const _)
  simp only [solo,sub_val,add_val,fixed_val]
  rw [integral_sub F' ((Borel.good (Borel.slice u.H u.W)).integrable _),
    integral_add F (integrable_const _),
    integral_sub ((Borel.good _).integrable _) (integrable_const _)]
  simp only [integral_const,probReal_univ,one_smul]
  ring

theorem separate_at {t : ℝ} (h : t ∈ Icc (0:ℝ) 0.16) :
    (solo u).val t + (solo u).val (-t) = changeD u t - dropD (-t) ∧
    (together u).val t + (together u).val (-t) =
      dropD t + 2*dropD (-t) - changeD u t := by
  have E := probe_polar d h
  have F := probe_polar d (t := 0) ⟨le_rfl,by norm_num⟩
  rw [neg_zero,D0 d,slice_base,normalized d] at F
  simp only [solo,together,add_val,sub_val,fixed_val,dropD,changeD,D0 d] at E ⊢
  constructor <;> linarith only [E,F]

end Reserve

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Reserve.separate
#check @Reserve.separate_at
#print axioms Reserve.separate
#print axioms Reserve.separate_at
