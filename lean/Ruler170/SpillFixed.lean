module

public import Ruler170.SpillAllowance

/-! Un par de coeficientes fijo para todas las varianzas y todos los frentes. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

def net (m : Factor) := m.pos.real univ - m.neg.real univ

theorem pair_net (m : Factor) : m.pairing (fun _ ↦ 1) = net m ^ 2 := by
  simp only [Factor.pairing,against,integral_const,smul_eq_mul,net]
  ring

variable {k : Tilt} (p : Profiles k)

theorem net_squares : ∑ i, net (p.N i)^2 = 1 := by
  simp_rw [← pair_net]
  rw [← p.plain _ (Good.const _)]
  simp

def firstWeight (i : Fin 2) := (9/8) * net (p.N i)
def otherWeight (i : Fin 2) := (-11/50) * net (p.N i)

def direction := (9/8:ℝ) • chosen.u - (11/50:ℝ) • chosen.v

def remainder (L : Signals) : Signals := fun i ↦ L i - net (p.N i) • direction

theorem trial_fixed (L : Signals) (w d : ℝ) :
    trial L (firstWeight p) (otherWeight p) w d =
      Shares.power (remainder p L) + d/w * 5.18675 := by
  rw [trial,Finset.sum_add_distrib,Shares.power,← Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg Spectral.weight
    funext x
    simp only [firstWeight,otherWeight,remainder,direction,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have E (i : Fin 2) : (firstWeight p i)^2/0.3 + (otherWeight p i)^2/0.05 =
      5.18675*net (p.N i)^2 := by unfold firstWeight otherWeight; ring
  simp_rw [E]
  rw [← Finset.mul_sum,net_squares,mul_one]

def Close (u : Front) (p : Profiles k) : Prop :=
  ∀ t ∈ Ico u.b 0.30,
    Shares.power (remainder p (curve u p t (trim u t))) ≤ allowance t

theorem Close.near {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (l : Light k) (v : Close u p) {t : ℝ} (h : t ∈ Ico u.b 0.30) : Reduced u p t := by
  apply trim_reduced d p l ⟨h.1,h.2.le⟩ (firstWeight p) (otherWeight p)
  rw [trial_fixed]
  exact (add_le_add (v t h) le_rfl).trans
    (fits_beta ⟨(begin_bound d).1.trans h.1,h.2⟩ d.limits.1)

theorem check_fixed {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (l : Light k)
    (env : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t))
    (low : ∀ t ∈ Ioo (0:ℝ) u.b,
      Shares.gap.price chosen (contours p u.b (u.first t) (u.second t)) ≤ Translation.price t)
    (v : Close u p)
    (far : ∀ t ∈ Icc (0.30:ℝ) 1,
      Shares.excess.price chosen (contours p u.b (u.third t) (u.fourth t)) ≤
        Smoothed.fixedPrice) : Checks u p chosen :=
  checks d p env low (fun _ ht ↦ Close.near p d l v ht) far

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @net_squares
#check @trial_fixed
#check @Close.near
#check @check_fixed
#print axioms net_squares
#print axioms trial_fixed
#print axioms Close.near
#print axioms check_fixed
