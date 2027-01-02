module

public import Ruler170.InnerBand

/-!
# Cost of the two outer bands

The exact identity uses a signed functional. Testing it on the shorter
interval costs at most the length missing on one side times the uniform
price. Both sides of the overflow have already been paid for.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual Bands

namespace Smoothed

variable {s : Setting} (u : Smoothed s) {r : ℝ}

def Price : Prop := ∀ t ∈ Icc (0:ℝ) (21/20), u.y.val t ≤ 20

theorem av_range (h : u.Price) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
    0 ≤ average s.μ u.y.val t ∧ average s.μ u.y.val t ≤ 20 := by
  obtain ⟨_,he,hn,_⟩ := u.multiplier
  have H : ∀ᵐ z ∂kernel s.μ, 0 ≤ u.y.val (t-z) ∧ u.y.val (t-z) ≤ 20 := by
    filter_upwards [kernel_support s.μ] with z hz
    have hw : |t-z| ∈ Icc (0:ℝ) (21/20) :=
      ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [ht.1,hz.2],by linarith [ht.2,hz.1]⟩⟩
    have ew : u.y.val |t-z| = u.y.val (t-z) := by
      rcases le_total 0 (t-z) with l|l
      · rw [abs_of_nonneg l]
      · rw [abs_of_nonpos l,he]
    rw [← ew]
    exact ⟨hn _ hw,h _ hw⟩
  refine ⟨integral_nonneg_of_ae (H.mono fun _ k ↦ k.1),?_⟩
  have B : ∀ᵐ z ∂kernel s.μ, ‖u.y.val (t-z)‖ ≤ 20 := by
    filter_upwards [H] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg hz.1]
    exact hz.2
  have E := norm_integral_le_of_norm_le_const B
  rw [kernel_mass s.small,mul_one,Real.norm_eq_abs] at E
  exact (le_abs_self _).trans E

theorem excess_eval (h : Guard s.μ r) :
    s.signedExcess = lift (extra s.μ r) - lift (strip r) := by
  have A := lift_eq h.balance
  have B := lift_eq (Bands.split h.hi)
  rw [lift_sum] at A B
  change lift (correlation s.μ) - lift (seg 1) = _
  rw [← A,← B]
  exact @_root_.add_sub_add_right_eq_sub X _ _ _ _

theorem half_price (h : Guard s.μ r) (cap : u.Price) :
    2*u.paid ≤ read u.y (s.K (lift (extra s.μ r))) := by
  have pos : ∀ᵐ t ∂extra s.μ r, 0 ≤ average s.μ u.y.val t :=
    h.support_extra.mono fun t ht ↦ (u.av_range cap t ht).1
  have ht : Integrable (average s.μ u.y.val) (extra s.μ r) :=
    (Borel.integrable (kernel s.μ) _ u.y).integral_prod_right
  have T := integral_mono_measure (h.both s.b_pos) pos ht
  rw [← move,← move,lift_sum,← reverse_lift,_root_.map_add (smooth s.μ),
    _root_.map_add (read u.y),← commute,reverse_read,rev_eq u.multiplier.2.1,← two_mul] at T
  rw [paid,← move]
  exact T

theorem band_price (h : Guard s.μ r) (cap : u.Price) :
    read u.y (s.K (lift (strip r))) ≤ 2*20*(1-r) := by
  rw [Setting.K,move]
  have B : ∀ᵐ t ∂strip r, average s.μ u.y.val t ≤ 20 :=
    (strip_range r).mono fun t ht ↦ (u.av_range cap t ht).2
  have I : Integrable (average s.μ u.y.val) (strip r) :=
    (Borel.integrable (kernel s.μ) _ u.y).integral_prod_right
  refine (integral_mono_ae I (integrable_const _) B).trans_eq ?_
  rw [integral_const,depth h.lo h.hi,smul_eq_mul]
  ring

theorem allowance (h : Guard s.μ r) (cap : u.Price) :
    u.B + u.G + u.E + s.z^2/(2*s.m) ≤
      s.J + s.J^2/(2*s.m) + 20*(1-r) := by
  have E := u.identity
  rw [charge,excess_eval h,_root_.map_sub s.K,_root_.map_sub (read u.y)] at E
  linarith only [E,u.half_price h cap,u.band_price h cap]

end Smoothed
end Ruler170.Borel

#print axioms Ruler170.Borel.Smoothed.allowance
