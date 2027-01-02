module

public import Ruler170.BandBound
public import Ruler170.CutMeasure
public import Ruler170.FastSigns

/-!
# Quadratic convergence on both sides of the original finite statistic

No new choice of the integer array or of its normalization is made.
The additional hypothesis WideBlocks is used only on the lower side.
-/

@[expose] public section
open SparseRulers SparseRulers.Reference
noncomputable section

namespace Ruler170.Bands

open IntegerSeries Stationary
variable {H V P : ℝ → ℝ} (T : Tables H V P)
  (loc : Branches.Certificate) (blocks : Borel.WideBlocks)

include T loc blocks in
theorem large {t : ℕ} (ht : 10^10 ≤ t) :
    number < 1 / Real.sqrt (coefficient t) + 8000000000/(t:ℝ)^2 := by
  have B : (10:ℝ)^10 ≤ t := by exact_mod_cast ht
  have U : (0:ℝ) < t := by linarith only [B]
  obtain ⟨μ,i,r,g,e,m⟩ := sample (by omega : 2 ≤ t)
  have E : 1-r < 2/(t:ℝ)^2 := by
    rw [e]
    field_simp
    linarith
  have G : 1-r ≤ 2e-20 := by
    apply E.le.trans
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ (by norm_num) B 2]
  have F : r < 1 := sub_pos.mp (e.symm ▸
    (div_pos (by linarith only [B]) (by positivity) : 0 < (2*(t:ℝ)-1)/(t:ℝ)^3))
  have E' : 4000000000*(1-r) < 8000000000/(t:ℝ)^2 := by
    rw [show (8000000000:ℝ)/(t:ℝ)^2=4000000000*(2/(t:ℝ)^2) by ring]
    exact mul_lt_mul_of_pos_left E (by norm_num)
  exact (g.bound G F T loc blocks).trans_lt (add_lt_add_of_le_of_lt m E')

include T loc blocks in
theorem quadratic {t : ℕ} (ht : 48 ≤ t) :
    (t:ℝ)*rulerConstant - 30000000000/t < t / Real.sqrt (coefficient t) ∧
    (t:ℝ)/Real.sqrt (coefficient t) < t*rulerConstant + 15/t := by
  have hp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  obtain ⟨lo,hi⟩ := Balanced.real_cut ht
  refine ⟨?_,hi⟩
  rcases lt_or_ge t (10^10) with L|L
  · have l : (t:ℝ) < 10^10 := by exact_mod_cast L
    have q : (17:ℝ)/6 < 30000000000/t := by
      apply (lt_div_iff₀ hp).mpr
      linarith only [l]
    linarith only [lo,q]
  have up : rulerConstant ≤ number := by
    obtain ⟨a,b,f,w,S,Q⟩ := T.select.1
    have p := S.1.profile
    have := p.finite
    rw [Q]
    change rulerConstant ≤ a + ∫ x, f x
    rw [← p.mass]
    exact rulerConstant_le_mass _ (p.feasible (Profile.window S.1.atom (axis_bounds S.1.start).1))
  have C := mul_lt_mul_of_pos_left (up.trans_lt (large T loc blocks L)) hp
  rw [mul_add,mul_one_div,show (t:ℝ)*(8000000000/(t:ℝ)^2) = 8000000000/t by field_simp] at C
  have B : (8000000000:ℝ)/t < 30000000000/t := div_lt_div_of_pos_right (by norm_num) hp
  linarith only [C,B]

include T loc blocks in
theorem cut {t : ℕ} (ht : 48 ≤ t) :
    (t:ℝ)*rulerConstant - 30000000000/t < (Ruler170.cut t:ℝ)+1 ∧
    (Ruler170.cut t:ℝ) < t*rulerConstant+15/t := by
  have ht' : 0 < t := by omega
  have pos : 0 < count t := by
    have H := (coefficient_bounds (by omega : 2 ≤ t)).1
    by_contra! h
    rw [count_eq ht',Nat.eq_zero_of_le_zero h] at H
    simp at H
  refine ⟨?_,(Balanced.cut_interval ht).2⟩
  have tp : (0:ℝ) < t := by exact_mod_cast ht'
  by_cases eq : Ruler170.cut t = 3*t
  · rw [eq,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left coarse_bound tp.le,show (0:ℝ)<30000000000/t by positivity]
  apply (quadratic T loc blocks ht).1.trans
  by_contra! h
  have K : Ruler170.cut t + 1 ≤ Nat.sqrt (t^7/count t) :=
    (threshold ht' pos).mpr (by push_cast; exact h)
  unfold Ruler170.cut at K eq
  omega

/-- Two strict inequalities for the old numerator. -/
def Envelope : Prop := ∀ n : ℕ,
    (Arithmetic.u n:ℝ) - 2^n*rulerConstant < 1/2 + 1/(128*2^n) ∧
    (2:ℝ)^n*rulerConstant - Arithmetic.u n < 1/2 + min (3/50) (2^24/2^n)

include T loc blocks in
theorem envelope : Envelope := by
  intro n
  have old := (Balanced.asymmetric n).2
  rw [Arithmetic.u_eq] at old ⊢
  have ht : 48 ≤ scale n := by
    have : 0 < (2:ℕ)^n := by positivity
    unfold scale
    omega
  obtain ⟨L,U⟩ := cut T loc blocks ht
  have hs : (scale n:ℝ) = 48*2^n := by simp [scale]
  rw [hs] at U L
  have a : (48:ℝ)*numerator n ≤ Ruler170.cut (scale n) + (24:ℝ) := by
    exact_mod_cast (show 48*numerator n ≤ Ruler170.cut (scale n) + 24 by unfold numerator; omega)
  have b : (Ruler170.cut (scale n):ℝ) ≤ 48*numerator n + 23 := by
    exact_mod_cast (show Ruler170.cut (scale n) ≤ 48*numerator n + 23 by unfold numerator; omega)
  have u : (15:ℝ)/(48*2^n) ≤ 48*(1/(128*2^n)) := by field_simp; norm_num
  have l : (30000000000:ℝ)/(48*2^n) ≤ 48*(2^24/2^n) := by field_simp; norm_num
  refine ⟨by linarith only [U,a,u],?_⟩
  rcases min_choice (3/50:ℝ) (2^24/2^n) with h|h
  · rw [h]
    linarith only [old]
  · rw [h]
    linarith only [L,b,l]

end Ruler170.Bands

#print axioms Ruler170.Bands.large
#print axioms Ruler170.Bands.quadratic
#print axioms Ruler170.Bands.envelope
