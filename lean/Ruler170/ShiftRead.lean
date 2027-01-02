module

public import Ruler170.ShiftCost

/-! Lectura de las dos correlaciones en la banda ampliada de la ley. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

theorem phi_eq (u : Front) (t : ℝ) :
    u.phi.val t = Stationary.corr u.h u.h t := by
  rw [Front.phi,← right_read,reverse_read,Front.H,signed_read,Stationary.corr]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change u.h x * (mirrorAt t u.hT).val (-x) = u.h x * u.h (x+t)
  rw [mirrorAt_apply,sub_neg_eq_add,add_comm t]
  rfl

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem knot {w : ℝ → ℝ} (S : Stationary.Solution u.a u.b u.h w) : w u.b ≤ 0.162 := by
  have g := begin_bound d
  have r := Gap.w_major d (x := u.b) ⟨le_rfl,by linarith only [g.2]⟩
  rw [exactSource_eq A Z S d.variation] at d
  rw [d.first,sub_self] at r
  change S.extension.val u.b ≤ _ at r
  rw [S.extension_on (by linarith only [g.1]) (by linarith only [g.2])] at r
  linarith only [r]

theorem right_eq {w : ℝ → ℝ} (S : Stationary.Solution u.a u.b u.h w)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1.16) :
    (right u.H u.W).val t = Stationary.corr S.seed.val u.h t := by
  have g := begin_bound d
  rw [exactSource_eq A Z S d.variation] at d
  rw [← right_read,Front.H,signed_read,seed_corr,← S.seed_integral,d.first]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mirrorAt_apply]
  by_cases h : x ∈ Icc u.b 1
  · have e : |t-x| ≤ 1 := abs_le.mpr ⟨by linarith only [h.2,ht.1],by linarith only [g.1,h.1,ht.2]⟩
    change u.h x * S.extension.val (t-x) = _
    rw [S.extension_agrees _ e,S.seed_eval]
  rw [u.primal.off _ h,zero_mul,zero_mul]

theorem left_second {x z : ℝ} (hx : x ∈ Icc (0.05:ℝ) 1.11) (hz : |z| ≤ 0.05) :
    |second (right u.H u.W).val x z| ≤ 30*z^2 + 0.26*Wide.Kink.tent (1-u.b) z x := by
  obtain ⟨w,S⟩ := d.stationary
  have j : x+z ∈ Icc (0:ℝ) 1.16 := by
    constructor <;> linarith only [hx.1,hx.2,(abs_le.mp hz).1,(abs_le.mp hz).2]
  have k : x-z ∈ Icc (0:ℝ) 1.16 := by
    constructor <;> linarith only [hx.1,hx.2,(abs_le.mp hz).1,(abs_le.mp hz).2]
  have m : x ∈ Icc (0:ℝ) 1.16 := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [second,right_eq d S j,right_eq d S k,right_eq d S m]
  exact w_cost S (begin_bound d).1 (knot d S) hx hz

theorem right_second {x z : ℝ} (hx : x ∈ Icc (0.05:ℝ) 1.11) (hz : |z| ≤ 0.05) :
    |second u.phi.val x z| ≤ 27*z^2 := by
  obtain ⟨w,S⟩ := d.stationary
  rw [second,phi_eq,phi_eq,phi_eq]
  exact h_cost S (begin_bound d).1 hx hz

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.knot
#check @Shift.right_eq
#check @Shift.left_second
#check @Shift.right_second
#print axioms Shift.knot
#print axioms Shift.right_eq
#print axioms Shift.left_second
#print axioms Shift.right_second
