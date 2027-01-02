module

public import Ruler170.Secant

/-!
# Comparing two free boundaries on their common domain

The earlier solution is clipped only in this comparison. The removed
strip has length and height proportional to the boundary separation.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary

def cut (r : ℝ) (f : ℝ → ℝ) := (Icc r 1).indicator f
def mean (f g : ℝ → ℝ) := (0.5 : ℝ) • (f+g)

variable {a b s r : ℝ} {f g h v : ℝ → ℝ}

theorem Piece.cut_at (hf : Piece s f) (r : ℝ) : Piece r (cut r f) := by
  obtain ⟨K,hK⟩ := hf.bdd
  refine ⟨hf.meas.indicator measurableSet_Icc,⟨K,fun t ↦ ?_⟩,
    fun _ e ↦ indicator_of_notMem e _⟩
  by_cases ht : t ∈ Icc r 1
  · rw [cut,indicator_of_mem ht]
    exact hK _
  · rw [cut,indicator_of_notMem ht,abs_zero]
    exact (abs_nonneg _).trans (hK t)

theorem Piece.mean_of (hf : Piece s f) (hg : Piece s g) : Piece s (mean f g) :=
  (hf.add hg).smul _

theorem mean_eval (f g : ℝ → ℝ) (x : ℝ) : mean f g x = (f x + g x)/2 := by
  simp only [mean,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem Piece.polarize (hf : Piece s f) (hg : Piece s g) (a b t : ℝ) :
    joint ((a+b)/2) (mean f g) (b-a) (g-f) t =
      (b*g t+phi g t)-(a*f t+phi f t) := by
  have E (u : ℝ → ℝ) (hu : Piece s u) :
      corr (mean f g) u t = 0.5 * (corr f u t + corr g u t) := by
    unfold corr
    simp only [mean,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_assoc (0.5:ℝ),add_mul]
    rw [integral_const_mul,integral_add (hf.product hu.integrable _) (hg.product hu.integrable _)]
  have F (u : ℝ → ℝ) (hu : Piece s u) :
      corr u (mean f g) t = 0.5 * (corr u f t + corr u g t) := by
    unfold corr
    simp only [mean,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_left_comm (u _) (0.5:ℝ),mul_add]
    rw [integral_add ((hu.product hf.integrable t).const_mul _) ((hu.product hg.integrable t).const_mul _),
      integral_const_mul,integral_const_mul]
  unfold joint linear
  rw [(hf.mean_of hg).corr_sub_right hg hf, hg.corr_sub_left hf (hf.mean_of hg),
    E _ hg,E _ hf,F _ hg,F _ hf,mean_eval,Pi.sub_apply]
  change _ = (b*g t + corr g g t) - (a*f t + corr f f t)
  ring

theorem Candidate.loss (c : Candidate a s f) (hr : r ∈ axis) (hs : s ≤ r)
    {t : ℝ} (ht : t ∈ Icc r 1) :
    |a * cut r f t + phi (cut r f) t - 1| ≤ 8*(r-s)^2 := by
  let k := cut r f
  have hK := c.piece.cut_at r
  have ht' : t ∈ Icc s 1 := ⟨hs.trans ht.1,ht.2⟩
  have E : a * k t + phi k t - 1 = phi k t - phi f t := by
    have H : k t = f t := indicator_of_mem ht _
    rw [H]
    linarith only [c.eqn t ht']
  let D (x : ℝ) := k x*k (x+t)-f x*f (x+t)
  have tail (x : ℝ) (hx : s ≤ x) : k (x+t) = f (x+t) := by
    by_cases h : x+t ≤ 1
    · exact indicator_of_mem (show x+t ∈ Icc r 1 from
        ⟨by linarith [ht.1,c.start_pos],h⟩) _
    · rw [show k (x+t) = 0 from hK.off _ (fun h' ↦ h h'.2),c.off _ (fun h' ↦ h h'.2)]
  have off : ∀ x, x ∉ Icc s r → D x = 0 := by
    intro x hx
    by_cases h : x < s
    · unfold D
      rw [show k x = 0 from hK.off x (fun p ↦ by linarith [p.1]),
        c.off x (fun p ↦ by linarith [p.1]),zero_mul,zero_mul,sub_zero]
    have h' : r ≤ x := le_of_lt (lt_of_not_ge fun p ↦ hx ⟨le_of_not_gt h,p⟩)
    have hx' : k x = f x := by
      by_cases e : x ≤ 1
      · exact indicator_of_mem (show x ∈ Icc r 1 from ⟨h',e⟩) _
      · rw [show k x = 0 from hK.off x (fun p ↦ e p.2),c.off x (fun p ↦ e p.2)]
    unfold D
    rw [hx',tail _ (le_of_not_gt h),sub_self]
  have bd (x : ℝ) (hx : x ∈ Icc s r) : ‖D x‖ ≤ 8*(r-s) := by
    have inc := c.monotone (show x ≤ 1 from hx.2.trans (axis_one hr)) (axis_one hr) hx.2
    have hsmall := (c.chord hr hs).2
    have nn := sub_nonneg.mpr hs
    have small : |k x - f x| ≤ 4.5*(r-s) := by
      by_cases e : x ∈ Icc r 1
      · rw [show k x = f x from indicator_of_mem e _,sub_self,abs_zero]
        positivity
      · rw [show k x = 0 from indicator_of_notMem e _,zero_sub,abs_neg,
          abs_of_nonneg (c.nonneg _)]
        exact inc.trans hsmall
    unfold D
    rw [tail _ hx.1,← sub_mul,Real.norm_eq_abs,abs_mul]
    have L := mul_le_mul small (c.height (x+t)) (abs_nonneg _) (by positivity)
    linarith only [L,nn]
  rw [E, phi,phi,← integral_sub (hK.product hK.integrable t) (c.piece.product c.integrable t)]
  change |∫ x, D x| ≤ _
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top bd).trans ?_
  rw [Real.volume_real_Icc_of_le hs]
  exact le_of_eq (by ring)

/-- Tests on the trial tangent extended to a specified free boundary,
and a linear norm estimate throughout the corresponding neighbourhood. -/
structure Responses (h v : ℝ → ℝ) : Prop where
  base : Family h
  trial : Tangent h v
  patch : ∀ s ∈ axis, ∃ p, Piece s p ∧ (∀ t, |p t| ≤ 5.3) ∧ size p ≤ 2.431 ∧
    5.28 ≤ p s ∧ (∀ t, 0.160297 ≤ t → p t = v t) ∧
    (∀ x ∈ Icc s 1, |linear a₀ h p x + h x| ≤ 0.0043)
  estimate : ∀ s ∈ axis, ∀ (a : ℝ) (f : ℝ → ℝ), Piece s f →
    |a-a₀| ≤ 0.00036 → (∀ t, |f t - h t| ≤ 0.00381) →
    ∀ g, Piece s g → ∀ E : ℝ, 0 ≤ E →
    (∀ t ∈ Icc s 1, |linear a f g t| ≤ E) → ∀ t, |g t| ≤ 7.726*E

namespace Responses
variable (data : Responses h v)
include data

theorem means (A : Candidate a s f) (B : Candidate b r g) :
    |(a+b)/2-a₀| ≤ 0.00036 ∧ ∀ t, |mean (cut r f) g t - h t| ≤ 0.00381 := by
  obtain ⟨ha,hf⟩ := data.base.full A
  obtain ⟨hb,hg⟩ := data.base.full B
  obtain ⟨q,tr,hq⟩ := data.base.clip _ B.start
  constructor
  · rw [abs_le]
    constructor <;> linarith only [abs_le.mp ha,abs_le.mp hb]
  intro t
  have K : |cut r f t - h t| ≤ 0.00381 := by
    by_cases ht : t ∈ Icc r 1
    · rw [cut,indicator_of_mem ht]
      exact hf t
    · rw [cut,indicator_of_notMem ht, ← tr.bound.base.off t ht]
      exact (hq t).trans (by norm_num)
  rw [mean_eval,abs_le]
  constructor <;> linarith only [abs_le.mp K,abs_le.mp (hg t)]

theorem comparison (A : Candidate a s f) (B : Candidate b r g) (hs : s ≤ r) :
    ∃ p : ℝ → ℝ, (∀ t, |p t| ≤ 5.3) ∧ 5.28 ≤ p r ∧ (∀ t, 0.160297 ≤ t → p t = v t) ∧
      ∀ t, r ≤ t → |g t - f t - (b-a)*p t| ≤ 0.221 * |b-a| + 62*(r-s)^2 := by
  obtain ⟨p,hp,ph,pa,pl,pe,pr⟩ := data.patch _ B.start
  let k := cut r f
  let m := mean k g
  let u := (a+b)/2
  have hk : Piece r k := A.piece.cut_at _
  have hm : Piece r m := hk.mean_of B.piece
  obtain ⟨hu,hh⟩ := data.means A B
  have H := axis_left centre_mem data.base.central.fine.base
  have C := linear_change (axis_left B.start hm) H (axis_left B.start hp) hu hh ph pa
  let D := (g-k)-(b-a) • p
  have hd : Piece r D := (B.piece.sub hk).sub (hp.smul _)
  let e := 0.0286 * |b-a| + 8*(r-s)^2
  have bd (t : ℝ) (ht : t ∈ Icc r 1) : |linear u m D t| ≤ e := by
    have H₁ : |joint u m (b-a) (g-k) t| ≤ 8*(r-s)^2 := by
      rw [hk.polarize B.piece, B.eqn t ht,abs_sub_comm]
      exact A.loss B.start hs ht
    have H₂ : |linear u m p t + m t| ≤ 0.0286 := by
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (C t),abs_le.mp (hh t),abs_le.mp (pr t ht)]
    have id : linear u m D t =
        joint u m (b-a) (g-k) t - (b-a)*(linear u m p t + m t) := by
      unfold D joint
      rw [linear_sub hm (B.piece.sub hk) (hp.smul _),linear_smul]
      ring
    rw [id]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    unfold e
    linarith only [H₁,mul_le_mul_of_nonneg_left H₂ (abs_nonneg (b-a))]
  have L := data.estimate _ B.start u m hm hu hh _ hd e (by unfold e; positivity) bd
  refine ⟨p,ph,pl,pe,fun t ht ↦ ?_⟩
  have K : k t = f t := by
    by_cases he : t ≤ 1
    · exact indicator_of_mem (show t ∈ Icc r 1 from ⟨ht,he⟩) _
    · rw [hk.off t (fun h ↦ he h.2), A.off t (fun h ↦ he h.2)]
  have l := L t
  simp only [D,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,K,e] at l
  linarith only [l,abs_nonneg (b-a),sq_nonneg (r-s)]

end Responses
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Responses.comparison
