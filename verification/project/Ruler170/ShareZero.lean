module

public import Ruler170.ShareTests

/-!
# A genuine atom in the profile interface

At zero variance a unit point mass and a zero second component
realize every profile requirement. No limiting assertion about
convolutions of functions at their jumps is used.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open MeasureTheory.Measure
open scoped NNReal

def Profiles.Admissible {k : Tilt} (p : Profiles k) (v : ℝ) : Prop :=
  p.Even ∧ (v = 0 → k.H = dirac 0) ∧
  ∀ t, 0.556406*(gain p.T t * deficit v t) ≤ Smoothed.leakage v

theorem Profiles.Admissible.kernel {k : Tilt} {p : Profiles k} {v : ℝ}
    (h : p.Admissible v) : KernelTests k p.T v := ⟨p.match_H,h.2.1,h.2.2⟩

namespace Zero

def tilt : Tilt where
  K := dirac 0
  law := inferInstance
  symm := by rw [map_dirac' measurable_neg,neg_zero]
  band := (mem_ae_dirac_iff measurableSet_Icc).mpr (by norm_num)
  H := dirac 0
  dom := by
    intro I
    rw [smul_apply,ENNReal.smul_def,smul_eq_mul]
    exact le_mul_of_one_le_left' (by exact_mod_cast (show (1:ℝ≥0) ≤ 1.3 by rw [← NNReal.coe_le_coe]; norm_num))

def atom : Factor := ⟨dirac 0,0,inferInstance,inferInstance⟩
def empty : Factor := ⟨0,0,inferInstance,inferInstance⟩
def N : Factors := fun i ↦ if i = 0 then atom else empty

theorem fits (i : Fin 2) : enclosed 0 (N i) := by
  have a : confined 0 (dirac 0) := (mem_ae_dirac_iff measurableSet_Icc).mpr (by simp)
  have b : confined 0 0 := by simp [confined]
  unfold N
  split_ifs
  · exact ⟨a,b⟩
  exact ⟨b,b⟩

def profiles : Profiles tilt where
  width := 0
  nonneg := le_rfl
  cap := by norm_num
  N := N
  fits := fits
  plain := by
    intro g _
    simp [tilt,Fin.sum_univ_two,Factor.pairing,against,N,atom,empty]
  mixed := by
    intro g _
    simp [tilt,Fin.sum_univ_two,cross,phased,against,tuned_apply,N,atom,empty]

theorem admissible : profiles.Admissible 0 := by
  refine ⟨fun i ↦ ?_,fun _ ↦ rfl,fun t ↦ ?_⟩
  · change (N i).pos.map Neg.neg = (N i).pos ∧ (N i).neg.map Neg.neg = (N i).neg
    unfold N
    split_ifs <;> simp [atom,empty,map_dirac' measurable_neg]
  simp [deficit,flat,Spectral.base,span,Smoothed.leakage,min_eq_left (show 0 ≤ π/2 by positivity)]

end Zero
end Ruler170.Shares
#print axioms Ruler170.Shares.Zero.admissible
