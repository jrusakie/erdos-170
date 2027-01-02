module

public import Ruler170.JetFreeze

/-!
# The two orientations of the tangent equation

Only the direct slope is frozen. The direct forward profile has its
actual pointwise value at the first knot and at the closed right endpoint.
-/

@[expose] public section
open Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

theorem evalT_scale_S (u : Train) (s : ℤ) (x : ℝ) :
    evalT (scale S u) (S*s) x = evalT u s x := by
  rw [evalT,read_scale,Int.cast_mul,← div_mul_div_comm,div_self S_pos.ne',one_mul]
  rfl

def tangentTrack (neg pos last : Train) : Track :=
  ((pairTrack hNeg pos).plus (pairTrack neg hPos)).plus
    (Track.start (scale cA (frozen last pLevel) ++ shift B (scale S hEnd)))

def tangentCode := tangentTrack (source slope true false) (source slope false false)
  (source slope false true)

theorem tangent_eval (t : ℝ) :
    evalT tangentCode.seq (S*S) (1+t) =
      (evalT (mix (source forward true false) (source slope false false)) (S*S) (1+t) +
       evalT (mix (source slope true false) (source forward false false)) (S*S) (1+t)) +
      (a₀ * evalT (frozen (source slope false true) pLevel) S (1+t) +
       evalT (source forward false true) S t) := by
  change evalT ((mix hNeg (source slope false false) ++ mix (source slope true false) hPos) ++
    (scale cA (frozen (source slope false true) pLevel) ++ shift B (scale S hEnd)))
    (S*S) (1+t) = _
  rw [evalT_add,evalT_add,evalT_add,evalT_cA,evalT_slide,evalT_scale_S,hNeg_eq,hPos_eq,hEnd_eq]

private theorem tangent_estimate {u v w r x y z s : ℝ}
    (c : |u-x| ≤ 3e-69) (d : |v-y| ≤ 3e-69)
    (e : |w-z| ≤ 1e-70) (f : |r-s| ≤ 1e-70) :
    |(u+v) + (a₀*w+r) - (a₀*z+x+y+s)| ≤ 1e-66 := by
  rw [show (u+v) + (a₀*w+r) - (a₀*z+x+y+s) =
    ((u-x)+(v-y)) + (a₀*(w-z)+(r-s)) by ring]
  have E := mul_le_mul_of_nonneg_left e (abs_nonneg a₀)
  rw [← abs_mul] at E
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add c d))
    ((abs_add_le _ _).trans (add_le_add E f))).trans (by norm_num [a₀]))

theorem tangent_error {t : ℝ} (h : t ∈ Icc 0.160103 1) :
    |evalT tangentCode.seq (S*S) (1+t) -
      (a₀*slope.val (max b₀ t) + corr seed.val slope.val t +
        corr slope.val seed.val t + seed.val t)| ≤ 1e-66 := by
  rw [tangent_eval,← seed_eq]
  exact tangent_estimate (corr_close h_good p_good h.2) (corr_close p_good h_good h.2)
    (frozen_close p_good pLevel_eq h) (aligned h_good h.2)

theorem tangent_bridge {u : Train} (ok : tangentCode.test u = true) (H : Bounds pCaps u) :
    (∀ t ∈ Icc b₀ 1, |linear a₀ seed.val slope.val t + seed.val t| ≤ 2.63e-43) ∧
    ∀ t ∈ Ico 0.160103 b₀, |a₀*slope.val b₀ +
      corr seed.val slope.val t + corr slope.val seed.val t| ≤ 0.00084 := by
  have E {t : ℝ} (h : t ∈ Icc 0.160103 1) :
      |evalT u (S*S) (1+t) - (a₀*slope.val (max b₀ t) + corr seed.val slope.val t +
        corr slope.val seed.val t + seed.val t)| ≤ 1e-66 := by
    rw [evalT_agree tangentCode u ok]
    exact tangent_error h
  constructor
  · intro t h
    have ht : t ∈ Icc 0.160103 1 := ⟨centre_mem.1.trans h.1,h.2⟩
    have e := E ht
    rw [max_eq_right h.1] at e
    unfold linear
    apply H.transfer ht e
    rw [Caps.at_shift,ite_eq_right (by linarith only [h.1] : ¬ t < b₀-0.000001),
      ite_eq_right h.1.not_gt]
    norm_num [pCaps]
  intro t h
  have ht : t ∈ Icc 0.160103 1 := ⟨h.1,h.2.le.trans (by norm_num [b₀])⟩
  have e := E ht
  rw [max_eq_left h.2.le,h_piece.off t (fun p ↦ h.2.not_ge p.1),add_zero] at e
  apply H.transfer ht e
  rw [Caps.at_shift,ite_eq_left h.2]
  split <;> norm_num [pCaps]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.evalT_scale_S
#print axioms Ruler170.Jets.tangent_eval
#print axioms Ruler170.Jets.tangent_error
#print axioms Ruler170.Jets.tangent_bridge
