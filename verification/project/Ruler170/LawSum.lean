module

public import Ruler170.LawPeel

/-! Separación del presupuesto de la ley entre saltos y resto continuo. -/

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


theorem power_add {F G : Signals} (h : Shares.Valid F) (e : Shares.Valid G) :
    Shares.power (F+G) = Shares.power F + Shares.power G + 2 * pairing F G := by
  unfold Shares.power Shares.pairing
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold Spectral.weight dot
  have H := (h i).regular.second
  have E := (e i).regular.second
  have J := (Shares.prod (h i) (e i)).const_mul 2
  rw [← integral_const_mul,← integral_add H E]
  have HE : Integrable fun x ↦ F i x^2 + G i x^2 := H.add E
  rw [← integral_add HE J]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply]
  ring

theorem power_sum {F G : Signals} (h : Shares.Valid F) (e : Shares.Valid G)
    {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b)
    (u : Shares.power F ≤ a^2) (v : Shares.power G ≤ b^2) :
    Shares.power (F+G) ≤ (a+b)^2 := by
  have R : pairing F G ≤ a*b := by
    apply le_of_sq_le_sq _ (mul_nonneg p q)
    rw [mul_pow]
    exact (schwarz h e).trans (mul_le_mul u v (power_pos _) (sq_nonneg _))
  rw [power_add h e]
  linarith only [u,v,R]

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    {k : Tilt} (p : Profiles k) (v : p.Even)
include d v

theorem allowance {β : ℝ} (j : jumpBill (atBeta u β) ≤ 5.12) (l : gain p u ≤ 0.000041)
    (m : Shares.power (smooth p (atBeta u β)) ≤ 0.002^2) : LawBound (atBeta u β) p := by
  have g : 0 ≤ gain p u := power_pos _
  have f : Shares.power (jumps p (atBeta u β)) ≤ 0.0145^2 :=
    (jump_power p d v β).trans ((mul_le_mul j l g (by norm_num)).trans (by norm_num))
  rw [LawBound,peel p (atBeta u β) d.mass d.even]
  exact (power_sum (jump_valid p _) (smooth_valid p _) (by norm_num) (by norm_num) f m).trans
    (by norm_num)

theorem both (l : gain p u ≤ 0.000041)
    (m : Edges fun β ↦ Shares.power (smooth p (atBeta u β)) ≤ 0.002^2) :
    Edges fun β ↦ LawBound (atBeta u β) p :=
  ⟨allowance d p v (bills d).1 l m.1,allowance d p v (bills d).2 l m.2⟩

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.power_add
#check @Law.power_sum
#check @Law.allowance
#check @Law.both
#print axioms Law.power_add
#print axioms Law.power_sum
#print axioms Law.allowance
#print axioms Law.both
