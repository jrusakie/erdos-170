module

public import Ruler170.Limit
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The rational frequency in the localization proof

A single small-angle bound, followed by eleven double-angle identities.
All decimals in the proof are rational and rounded outwards.
-/

@[expose] public section
open Real
noncomputable section

namespace Ruler170.Harmonic

def freq : ℝ := 5059129290065581 / 2^50
def leech : ℝ := 2 - 2 * sin freq / freq

private theorem start {x l h : ℝ} (p : 0 ≤ x) (q : x ≤ 1)
    (lo : l ≤ x-x^3/6 - x^5/100) (hi : x-x^3/6 + x^5/100 ≤ h) :
    l ≤ sin x ∧ sin x ≤ h := by
  have E := sin_bound ((abs_of_nonneg p).trans_le q)
  rw [abs_of_nonneg p] at E
  obtain ⟨A,B⟩ := abs_le.mp E
  constructor <;> linarith only [A,B,lo,hi]

private theorem first {x y l h L H : ℝ} (e : l ≤ sin x ∧ sin x ≤ h)
    (arg : y = 2*x) (p : 0 ≤ l)
    (a : L ≤ 1-2*h^2) (b : 1-2*l^2 ≤ H) : L ≤ cos y ∧ cos y ≤ H := by
  rw [arg,cos_two_mul_eq_one_sub]
  exact ⟨a.trans (by linarith only [pow_le_pow_left₀ (p.trans e.1) e.2 2]),
    le_trans (by linarith only [pow_le_pow_left₀ p e.1 2]) b⟩

private theorem double {x y l h L H : ℝ} (e : l ≤ cos x ∧ cos x ≤ h)
    (arg : y = 2*x) (p : 0 ≤ l)
    (a : L ≤ 2*l^2-1) (b : 2*h^2-1 ≤ H) : L ≤ cos y ∧ cos y ≤ H := by
  rw [arg,cos_two_mul]
  exact ⟨a.trans (by linarith only [pow_le_pow_left₀ p e.1 2]),
    le_trans (by linarith only [pow_le_pow_left₀ (p.trans e.1) e.2 2]) b⟩

private theorem half :
    -0.6256062546797262550601 ≤ cos (freq/2) ∧ cos (freq/2) ≤ -0.6256062546796754523325 := by
  have e : 0.0010970235733972184799 ≤ sin (freq/4096) ∧ sin (freq/4096) ≤ 0.0010970235733972502568 := by
    apply start (by unfold freq; norm_num) (by unfold freq; norm_num) <;> unfold freq <;> norm_num
  have e11 : 0.9999975930785588214557 ≤ cos (freq/2048) ∧ cos (freq/2048) ≤ 0.9999975930785588215952 := by
    apply first e (by ring) <;> norm_num
  have e10 : 0.9999903723258218274708 ≤ cos (freq/1024) ∧ cos (freq/1024) ≤ 0.9999903723258218280289 := by
    apply double e11 (by ring) <;> norm_num
  have e9 : 0.9999614894886715300453 ≤ cos (freq/512) ∧ cos (freq/512) ≤ 0.9999614894886715322777 := by
    apply double e10 (by ring) <;> norm_num
  have e8 : 0.9998459609208050857416 ≤ cos (freq/256) ∧ cos (freq/256) ≤ 0.9998459609208050946709 := by
    apply double e9 (by ring) <;> norm_num
  have e7 : 0.9993838911392961814005 ≤ cos (freq/128) ∧ cos (freq/128) ≤ 0.9993838911392962171123 := by
    apply double e8 (by ring) <;> norm_num
  have e6 : 0.9975363237374412011167 ≤ cos (freq/64) ∧ cos (freq/64) ≤ 0.9975363237374413438759 := by
    apply double e7 (by ring) <;> norm_num
  have e5 : 0.9901574343512181958502 ≤ cos (freq/32) ∧ cos (freq/32) ≤ 0.9901574343512187654803 := by
    apply double e6 (by ring) <;> norm_num
  have e4 : 0.9608234896019739425552 ≤ cos (freq/16) ∧ cos (freq/16) ≤ 0.9608234896019761986492 := by
    apply double e5 (by ring) <;> norm_num
  have e3 : 0.8463635563418290578166 ≤ cos (freq/8) ∧ cos (freq/8) ≤ 0.8463635563418377286491 := by
    apply double e4 (by ring) <;> norm_num
  have e2 : 0.4326625390071768999048 ≤ cos (freq/4) ∧ cos (freq/4) ≤ 0.4326625390072062546114 := by
    apply double e3 (by ring) <;> norm_num
  have e1 : -0.6256062546797262550601 ≤ cos (freq/2) ∧ cos (freq/2) ≤ -0.6256062546796754523325 := by
    apply double e2 (by ring) <;> norm_num
  exact e1

theorem band : π < freq ∧ freq < 2*π ∧ 1.398 < 2*π/freq := by
  unfold freq
  refine ⟨pi_lt_d2.trans (by norm_num),?_,(lt_div_iff₀ (by norm_num)).mpr ?_⟩ <;>
    linarith only [pi_gt_d4]

theorem half_pos : 0.780 < sin (freq/2) := by
  have p := sin_pos_of_pos_of_lt_pi (show 0 < freq/2 by unfold freq; norm_num)
    (by linarith only [band.2.1])
  have s := neg_nonneg.mpr (half.2.trans (by norm_num))
  have b := pow_le_pow_left₀ s (neg_le_neg half.1) 2
  nlinarith only [p,b,sin_sq_add_cos_sq (freq/2)]

theorem cosine : -0.2172336282114 ≤ cos freq ∧ cos freq ≤ -0.2172336282112 := by
  have p := neg_nonneg.mpr (half.2.trans (by norm_num))
  have u := pow_le_pow_left₀ p (neg_le_neg half.1) 2
  have d := pow_le_pow_left₀ (by norm_num : 0 ≤ -(-0.6256062546796754523325:ℝ))
    (neg_le_neg half.2) 2
  have e := cos_two_mul (freq/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  constructor <;> linarith only [d,u,e]

theorem sine : -0.9761196395803 ≤ sin freq ∧ sin freq ≤ -0.9761196395801 := by
  have p : sin freq ≤ 0 := by
    have e := sin_two_mul (freq/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [half_pos]) (half.2.trans (by norm_num))
  have h := neg_nonneg.mpr (cosine.2.trans (by norm_num))
  have u := pow_le_pow_left₀ h (neg_le_neg cosine.1) 2
  have d := pow_le_pow_left₀ (by norm_num : 0 ≤ -(-0.2172336282112:ℝ)) (neg_le_neg cosine.2) 2
  constructor <;> nlinarith only [u,d,p,sin_sq_add_cos_sq freq]

theorem bounds : 2.434467256422 < leech ∧ leech < 2.434467256423 := by
  unfold leech
  obtain ⟨l,u⟩ := sine
  unfold freq at *
  constructor <;> linarith only [l,u]

end Ruler170.Harmonic
#print axioms Ruler170.Harmonic.bounds
