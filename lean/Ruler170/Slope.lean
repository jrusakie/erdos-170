module

public import Ruler170.Truncation

/-!
# Comparing boundary distance, atom distance and density error

The estimates are homogeneous, including identical boundaries. No quotient
by the difference of two solution parameters occurs.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary
variable {a b s r : ℝ} {h v f g : ℝ → ℝ}

private theorem scalar {w u d P : ℝ} (hw : 0 ≤ w) (hs : w ≤ 0.0002)
    (hu : 1.9*w ≤ u) (hv : u ≤ 4.5*w)
    (hp : 5.28 ≤ P) (hq : |P| ≤ 5.3) (hh : |-u-d*P| ≤ 0.221 * |d| + 62*w^2) :
    w/3 ≤ -d ∧ -d ≤ w := by
  have E : 62*w^2 ≤ 0.0124*w := by linarith only [mul_le_mul_of_nonneg_right hs hw]
  by_cases hd : d ≤ 0
  · rw [abs_of_nonpos hd] at hh
    have H₁ := mul_le_mul_of_nonpos_left hp hd
    have H₂ := mul_le_mul_of_nonpos_left (abs_le.mp hq).2 hd
    constructor <;> linarith only [hw,hu,hv,abs_le.mp hh,E,H₁,H₂]
  · have hn := lt_of_not_ge hd
    rw [abs_of_pos hn] at hh
    exfalso
    linarith only [hn,hw,hu,(abs_le.mp hh).1,E,mul_le_mul_of_nonneg_left hp hn.le]

theorem Responses.ordered (data : Responses h v) (A : Candidate a s f)
    (B : Candidate b r g) (hs : s ≤ r) :
    (r-s)/3 ≤ a-b ∧ a-b ≤ r-s ∧
    (∀ t, |g t - f t| ≤ 13.5 * |b-a|) ∧
    size ((g-f)-(b-a) • v) ≤ 0.222 * |b-a| := by
  obtain ⟨p,hp,pl,pe,L⟩ := data.comparison A B hs
  have LE := L r le_rfl
  rw [B.boundary,zero_sub] at LE
  have H := A.chord B.start hs
  have len := axis_length B.start A.start
  have K := scalar (sub_nonneg.mpr hs) len H.1 H.2 pl (hp r) LE
  rw [neg_sub] at K
  have sep : r-s ≤ 3 * |b-a| := by linarith only [K.1,neg_le_abs (b-a)]
  have err : 0.221 * |b-a| + 62*(r-s)^2 ≤ 0.259 * |b-a| := by
    linarith only [sep,mul_le_mul_of_nonneg_right len (sub_nonneg.mpr hs),abs_nonneg (b-a)]
  have bd (t : ℝ) : |g t - f t| ≤ 13.5 * |b-a| := by
    by_cases ht : r ≤ t
    · have h₁ := abs_sub_le (g t - f t) ((b-a)*p t) 0
      rw [sub_zero,sub_zero,abs_mul] at h₁
      linarith only [h₁,L t ht,err,abs_nonneg (b-a),
        mul_le_mul_of_nonneg_left (hp t) (abs_nonneg (b-a))]
    · rw [B.off t (fun e ↦ ht e.1), zero_sub,abs_neg,abs_of_nonneg (A.nonneg _)]
      have hv := le_of_not_ge ht
      have hh := A.monotone (show t ≤ 1 from hv.trans (axis_one B.start)) (axis_one B.start) hv
      linarith only [hh,H.2,sep]
  refine ⟨K.1,K.2,bd,?_⟩
  have hev := ((axis_left B.start B.piece).sub (axis_left A.start A.piece)).sub
    ((axis_left centre_mem data.trial.piece).smul (b-a))
  have late (t : ℝ) (ht : 0.160297 ≤ t) :
      |((g-f)-(b-a) • v) t| ≤ 0.259 * |b-a| := by
    have ll := L t ((axis_bounds B.start).2.trans ht)
    rw [pe t ht] at ll
    exact ll.trans err
  have early (t) (_ht : t ∈ axis) : |((g-f)-(b-a) • v) t| ≤ 18.8 * |b-a| := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [bd t,mul_le_mul_of_nonneg_left (data.trial.height t) (abs_nonneg (b-a))]
  have e := hev.strip (A := 0.259 * |b-a|) (B := 18.8 * |b-a|) (by positivity)
    (by positivity) late early
  linarith only [e,abs_nonneg (b-a)]

theorem Responses.both (data : Responses h v) (A : Candidate a s f)
    (B : Candidate b r g) :
    |r-s| ≤ 3 * |b-a| ∧ |b-a| ≤ |r-s| ∧
    (∀ t, |g t - f t| ≤ 13.5 * |b-a|) ∧
    size ((g-f)-(b-a) • v) ≤ 0.222 * |b-a| := by
  rcases le_total s r with hs | hs
  · obtain ⟨l,u,b₁,b₂⟩ := data.ordered A B hs
    have hk : b ≤ a := by linarith
    refine ⟨?_,?_,b₁,b₂⟩ <;> rw [abs_of_nonneg (sub_nonneg.mpr hs),
      abs_of_nonpos (sub_nonpos.mpr hk)] <;> linarith only [l,u]
  · obtain ⟨l,u,b₁,b₂⟩ := data.ordered B A hs
    have hk : a ≤ b := by linarith
    rw [abs_sub_comm a b] at b₂
    have E : size ((g-f)-(b-a) • v) = size ((f-g)-(a-b) • v) := by
      unfold size
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rw [show g t - f t - (b-a)*v t = -(f t - g t - (a-b)*v t) by ring,abs_neg]
    refine ⟨?_,?_,fun t ↦ ?_,E.trans_le b₂⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonneg (sub_nonneg.mpr hk)]
      linarith only [l]
    · rw [abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonneg (sub_nonneg.mpr hk)]
      linarith only [u]
    · rw [abs_sub_comm,abs_sub_comm b a]
      exact b₁ t

end Ruler170.Stationary
#print axioms Ruler170.Stationary.Responses.both
