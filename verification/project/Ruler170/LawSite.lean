module

public import Ruler170.LawLocal

/-! Coste de un salto común a las dos componentes con pesos recíprocos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


def fee (b c a e : ℝ) :=
  1.09*(a^2 / Borel.weight b c + e^2*Borel.weight b c) - 2*a*e

theorem bill_eq (b c a e : ℝ) :
    bill (a*(√(Borel.weight b c))⁻¹) (e*√(Borel.weight b c)) = fee b c a e := by
  have P := weight_pos b c
  have s := sqrt_pos_of_pos P
  have h : 2*(a*(√(Borel.weight b c))⁻¹)*(e*√(Borel.weight b c)) = 2*a*e := by
    calc
      _ = 2*a*e*((√(Borel.weight b c))⁻¹*√(Borel.weight b c)) := by ring
      _ = 2*a*e := by rw [inv_mul_cancel₀ s.ne',mul_one]
  rw [bill,h,mul_pow,inv_pow,mul_pow,sq_sqrt P.le,fee,div_eq_mul_inv]

variable {k : Tilt} (p : Profiles k)

def site (b c a e : ℝ) (f : Test) :=
  contours p b (a • shift c f) ((-e) • shift c f)

theorem site_valid (b c a e : ℝ) (f : Test) : Shares.Valid (site p b c a e f) :=
  contour_valid p _ _ _

theorem site_eq (b c a e : ℝ) (f : Test) (i : Fin 2) (x : ℝ) :
    site p b c a e f i x = (Icc (b-p.width) (1+p.width)).indicator
      (fun z ↦ sway (a*(√(Borel.weight b c))⁻¹) (e*√(Borel.weight b c))
        ((p.N i).apply f.val) (z-c)) x := by
  by_cases h : x ∈ Icc (b-p.width) (1+p.width)
  · simp only [site,contours,Pi.add_apply,indicator_of_mem h,scale_filter,shift_filter,
      sway,swing_offset]
    ring
  simp only [site,contours,Pi.add_apply,indicator_of_notMem h,zero_mul,add_zero]

theorem site_off (b c a e : ℝ) (f : Test) (i : Fin 2) (m : Local ((p.N i).apply f.val))
    {x : ℝ} (h : 0.105 ≤ |x-c|) : site p b c a e f i x = 0 := by
  rw [site_eq]
  by_cases n : x ∈ Icc (b-p.width) (1+p.width)
  · rw [indicator_of_mem n,sway,m.short _ h,mul_zero]
  exact indicator_of_notMem n _

theorem site_bound (b c a e : ℝ) (f : Test) (m : ∀ i, Local ((p.N i).apply f.val)) :
    Shares.power (site p b c a e f) ≤ fee b c a e * Shares.power (products p.N f.val) := by
  unfold Shares.power
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← bill_eq]
  let r := a*(√(Borel.weight b c))⁻¹
  let s := e*√(Borel.weight b c)
  let F := sway r s ((p.N i).apply f.val)
  apply le_trans _ ((m i).cost r s)
  change _ ≤ ∫ x, F x ^ 2
  rw [← integral_sub_right_eq_self (fun x ↦ F x ^ 2) c]
  apply integral_mono (site_valid p b c a e f i).regular.second
    (((m i).signal r s).regular.second.comp_sub_right c)
  intro x
  change site p b c a e f i x ^ 2 ≤ F (x-c) ^ 2
  rw [site_eq]
  by_cases h : x ∈ Icc (b-p.width) (1+p.width)
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg (F (x-c))

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.bill_eq
#check @Law.site_eq
#check @Law.site_off
#check @Law.site_bound
#print axioms Law.bill_eq
#print axioms Law.site_eq
#print axioms Law.site_off
#print axioms Law.site_bound
