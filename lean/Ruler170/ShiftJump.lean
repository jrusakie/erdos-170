module

public import Ruler170.ShiftStrip

/-! Cotas de incremento hasta el borde y franjas que registran los saltos. -/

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

def Steps (f : ℝ → ℝ) (c r s : ℝ) := ∀ y z : ℝ, 0 ≤ z → -1 ≤ y → y+z ≤ 1 →
  |f y-f (y+z)| ≤ 8.2*z + c*(slab r z y + slab s z y)

variable {a b : ℝ} {h w : ℝ → ℝ} (S : Stationary.Solution a b h w)
include S

theorem h_left {x y : ℝ} (e : x ≤ y) (r : y ≤ 1) : |h y - h x| ≤ 8.2*(y-x) := by
  rcases le_or_gt b x with l|l
  · exact S.h_step l e r
  rw [S.1.off _ (fun k ↦ l.not_ge k.1)]
  rcases le_or_gt b y with m|m
  · have t := S.h_step le_rfl m r
    rw [S.1.boundary] at t
    linarith only [t,l]
  rw [S.1.off _ (fun k ↦ m.not_ge k.1),sub_zero,abs_zero]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr e)

theorem h_steps : Steps h 0 0 0 := by
  intro y z p _ r
  rw [zero_mul,add_zero,abs_sub_comm]
  simpa only [add_sub_cancel_left] using h_left S (le_add_of_nonneg_right p) r

theorem h_jump (x y : ℝ) {z : ℝ} (p : 0 ≤ z) :
    |h (y+(x+z))-h (y+x)| ≤ 8.2*z + 1.6*slab (1-x) z y := by
  rcases le_or_gt (y+(x+z)) 1 with r|r
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (slab_nonneg ..))
    simpa only [add_assoc,add_sub_add_left_eq_sub,add_sub_cancel_left] using
      h_left S (show y+x ≤ y+(x+z) by linarith only [p]) r
  rw [S.1.off _ (fun k ↦ r.not_ge k.2),zero_sub,abs_neg,abs_of_nonneg (S.1.nonneg _)]
  rcases le_or_gt (y+x) 1 with q|q
  · rw [slab_one (by linarith only [q]) (by linarith only [r]),mul_one]
    linarith only [S.h_top (y+x),p]
  rw [S.1.off _ (fun k ↦ q.not_ge k.2)]
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (slab_nonneg ..))

theorem w_jump (c : w b ≤ 0.162) {x y : ℝ} (l : b ≤ |x|) (r : |x| ≤ 1)
    (e : |y| ≤ 1) (g : ℝ) (p : 0 ≤ g) (cross : |y| < b → 1 ≤ g) :
    w |x| - w |y| ≤ 8.2*|x-y| + 0.162*g := by
  have t := abs_sub_abs_le_abs_sub x y
  rcases le_or_gt b |y| with s|s
  · rcases le_total |x| |y| with k|k
    · have h₁ := (abs_le.mp (w_step S l k e)).1
      have h₂ := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm y x] at h₂
      linarith only [h₁,h₂,p,abs_nonneg (x-y)]
    linarith only [(abs_le.mp (w_step S s k r)).2,t,p,abs_nonneg (x-y)]
  linarith only [(abs_le.mp (w_step S le_rfl l r)).2,t,s,c,cross s,
    (S.w_box |y|).1,abs_nonneg (x-y)]

theorem seed_steps (c : w b ≤ 0.162) : Steps S.seed.val 0.162 b (-b) := by
  intro y z p l r
  have i : |y| ≤ 1 := abs_le.mpr ⟨l,by linarith only [r,p]⟩
  have j : |y+z| ≤ 1 := abs_le.mpr ⟨by linarith only [l,p],r⟩
  let g := slab b z y + slab (-b) z y
  have t : 0 ≤ g := add_nonneg (slab_nonneg ..) (slab_nonneg ..)
  rw [S.seed_eval,S.seed_eval]
  apply abs_le.mpr
  constructor
  · rw [← neg_sub (w |y+z|) (w |y|),neg_le_neg_iff]
    rcases le_or_gt b |y+z| with a|a
    · have q : |y| < b → 1 ≤ g := by
        intro e
        have u : b ≤ y+z := by
          rcases le_abs.mp a with d|d
          · exact d
          linarith only [(abs_lt.mp e).1,p,d]
        unfold g
        rw [slab_one (abs_lt.mp e).2.le u]
        exact le_add_of_nonneg_right (slab_nonneg ..)
      simpa only [add_sub_cancel_left,abs_of_nonneg p] using w_jump S c a j i g t q
    rw [S.2.1.off _ (fun k ↦ a.not_ge k.1)]
    linarith only [t,p,(S.w_box |y|).1]
  rcases le_or_gt b |y| with a|a
  · have q : |y+z| < b → 1 ≤ g := by
      intro e
      have u : y ≤ -b := by
        rcases le_abs.mp a with d|d
        · linarith only [(abs_lt.mp e).2,p,d]
        linarith only [d]
      unfold g
      rw [slab_one u (abs_lt.mp e).1.le]
      exact le_add_of_nonneg_left (slab_nonneg ..)
    have h₁ := w_jump S c a i j g t q
    rw [abs_sub_comm,add_sub_cancel_left,abs_of_nonneg p] at h₁
    exact h₁
  rw [S.2.1.off _ (fun k ↦ a.not_ge k.1)]
  linarith only [t,p,(S.w_box |y+z|).1]

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.h_steps
#check @Shift.h_jump
#check @Shift.seed_steps
#print axioms Shift.h_steps
#print axioms Shift.h_jump
#print axioms Shift.seed_steps
