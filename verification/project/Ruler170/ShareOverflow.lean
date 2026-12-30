module

public import Ruler170.ShareGapMass

/-!
# Two different mass bounds for the excess

The even term is charged to all of the excess. For the directed
term the second point must be at least 0.2, independently of atoms
at the endpoints of the interval.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable {s : Setting} (w : Corners s) (k : Tilt)

def globalLoss := ceiling (mean k.K w.W) (Icc 0 1)

theorem excess_mono (s : Setting) {f g : Test}
    (h : ∀ r ∈ Icc s.b 1, f.val r ≤ g.val r) : read f s.E ≤ read g s.E := by
  rw [Setting.E,(read _).map_smul,(read _).map_smul,smul_eq_mul,smul_eq_mul,evaluate,evaluate]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one s.a_pos.le)
  apply integral_mono_ae ((good _).integrable _) ((good _).integrable _)
  have e : ∀ᵐ r ∂overflow s.μ s.b, r ∈ Icc s.b 1 :=
    ae_mono (show overflow s.μ s.b ≤ (Dual.cross s.μ).restrict (Icc s.b 1) from Measure.sub_le)
      (ae_restrict_mem measurableSet_Icc)
  exact e.mono h

theorem even_mass (d : Localization.Data s.a s.b s.μ) {t : ℝ} (a : t ∈ Icc s.b 1) :
    (right s.E (mean k.K w.W)).val t ≤ 0.00059053 * globalLoss w k := by
  have E : read (mirrorAt t (mean k.K w.W)) s.E ≤ read (fixed (globalLoss w k)) s.E := by
    apply excess_mono
    intro r hr
    rw [mirrorAt_apply]
    have c := k.even w.W w.even (t-r)
    have e : (mean k.K w.W).val (t-r) = (mean k.K w.W).val |t-r| := by
      rcases le_total 0 (t-r) with l | l
      · rw [abs_of_nonneg l]
      rw [abs_of_nonpos l,c]
    rw [e]
    have b := s.b_pos
    exact below _ (show |t-r| ∈ Icc (0:ℝ) 1 from ⟨abs_nonneg _,abs_le.mpr
      ⟨by linarith only [hr.2,b,a.1],by linarith only [a.2,b,hr.1]⟩⟩)
  rw [read_fixed,s.total_E,right_read,mul_comm (globalLoss w k)] at E
  exact E.trans (mul_le_mul_of_nonneg_right d.excess (ceiling_pos _ _))

def last := Branches.window (Icc (0.20:ℝ) 1) measurableSet_Icc

theorem later (s : Setting) (d : Localization.Data s.a s.b s.μ) :
    read last s.E ≤ 0.00024125 := by
  rw [Setting.E,(read _).map_smul,smul_eq_mul,evaluate]
  have E : (∫ t, last.val t ∂overflow s.μ s.b) = (overflow s.μ s.b).real (Icc 0.20 1) :=
    integral_indicator_one measurableSet_Icc
  rw [E,one_div,inv_mul_eq_div]
  exact d.later

namespace Profiles
variable {k : Tilt} (p : Profiles k)

def lastLoss := ceiling (loss w k) (Icc (s.b-2*p.width) 1)

theorem late_mass (d : Localization.Data s.a s.b s.μ) {t : ℝ} (a : t ∈ Icc s.b 1) :
    -(0.00024125 * p.lastLoss w) ≤ (slice s.E (s.tests d k w).g).val t := by
  have q : 0 ≤ p.lastLoss w := ceiling_pos _ _
  have E : read ((-p.lastLoss w) • last) s.E ≤ read (shift t (s.tests d k w).g) s.E := by
    apply excess_mono
    intro r hr
    change -p.lastLoss w * (Icc (0.20:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) r ≤ (s.tests d k w).g.val (r-t)
    by_cases b : r-t < s.b-2*p.width
    · rw [p.early s d w b]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have u : 0.160103 ≤ s.b := s.sol.1.start.1
    have e : r ∈ Icc (0.20:ℝ) 1 := ⟨by linarith only [u,p.cap,a.1,b],hr.2⟩
    rw [indicator_of_mem e,mul_one]
    exact floor w k d (show r-t ∈ Icc (s.b-2*p.width) 1 from
      ⟨not_lt.mp b,by linarith only [hr.2,a.1,u]⟩)
  rw [read_smul,left_read] at E
  linarith only [E,mul_le_mul_of_nonneg_right (later s d) q]

end Profiles
end Ruler170.Shares
#print axioms Ruler170.Shares.Profiles.late_mass
