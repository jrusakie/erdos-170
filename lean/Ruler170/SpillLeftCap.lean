module

public import Ruler170.SpillLeftIntegral

/-! Potencia del primer sumando en los tres tramos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Wide

variable {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)

include d

theorem left_cap {a t j : ℝ} (l : 0.05 ≤ a) (q : a ≤ t) (h : t ∈ Icc (0.30:ℝ) 1)
    (f : Test) (off : ∀ x ∈ Ico (0.05:ℝ) a, f.val x = 0)
    (on : ∀ x ∈ Icc a 1.11, f.val x = (u.third t).val x)
    (p : 0 ≤ j) (c : 4*flux (wave u) 4 (t-a)+0.32 ≤ j*exp (4*(t-a))) :
    Spectral.weight (left u.b f) ≤ 34.52 * (j * exp (-4*a)/4) := by
  have E := flux_mono (wave u) (-4) (show 1.11-t ≤ 1 by linarith only [h.1])
  have X : exp (-4*t)*(flux (wave u) 4 (t-a) + flux (wave u) (-4) (1.11-t))
      ≤ j * exp (-4*a)/4 := by
    have H := mul_le_mul_of_nonneg_left
      (show 4*(flux (wave u) 4 (t-a) + flux (wave u) (-4) (1.11-t)) ≤ j*exp (4*(t-a))
        by linarith only [E,right_wave d,c]) (exp_pos (-4*t)).le
    rw [mul_left_comm _ j,← exp_add,show -4*t+4*(t-a) = -4*a by ring] at H
    linarith only [H]
  rw [left_eq d l q h f off on]
  exact (mul_le_mul_of_nonneg_left X (by positivity)).trans
    (mul_le_mul_of_nonneg_right (left_scale (begin_bound d).2) (by positivity))

theorem left_blade {t : ℝ} (ht : t ∈ Icc (0.30:ℝ) 0.35) :
    Spectral.weight (left u.b (u.third t - blade u t)) ≤ 1.05 := by
  have C := crest800 d (t-0.27) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  apply (left_cap d (by norm_num) (by linarith only [ht.1])
    ⟨ht.1,ht.2.trans (by norm_num)⟩ _ _ _ (by norm_num) C).trans
  · linarith only [br2700.down.2]
  · intro x hx
    rw [sub_val,blade_on t hx,sub_self]
  intro x hx
  rw [sub_val,blade_off t (fun h ↦ h.2.not_ge hx.1),sub_zero]

theorem left_raw {t j : ℝ} (h : t ∈ Icc (0.30:ℝ) 1) (p : 0 ≤ j)
    (c : 4*flux (wave u) 4 (t-0.05)+0.32 ≤ j*exp (4*(t-0.05))) :
    Spectral.weight (left u.b (u.third t)) ≤ 34.52 * (j * exp (-4*0.05)/4) :=
  left_cap d le_rfl (le_trans (by norm_num) h.1) h _
    (fun _ hx ↦ False.elim (hx.2.not_ge hx.1)) (fun _ _ ↦ rfl) p c

theorem left_middle {t : ℝ} (ht : t ∈ Icc (0.35:ℝ) 0.51) :
    Spectral.weight (left u.b (u.third t)) ≤ 2.2 := by
  have C := crest_middle d (t-0.05) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  apply (left_raw d ⟨le_trans (by norm_num) ht.1,ht.2.trans (by norm_num)⟩ (by norm_num) C).trans
  linarith only [br500.down.2]

theorem left_end {t : ℝ} (ht : t ∈ Icc (0.51:ℝ) 1) :
    Spectral.weight (left u.b (u.third t)) ≤ 3.25 := by
  have C := crest_end d (t-0.05) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  apply (left_raw d ⟨le_trans (by norm_num) ht.1,ht.2⟩ (by norm_num) C).trans
  linarith only [br500.down.2]

end Wide

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Wide.left_blade
#check @Wide.left_middle
#check @Wide.left_end
#print axioms Wide.left_blade
#print axioms Wide.left_middle
#print axioms Wide.left_end
