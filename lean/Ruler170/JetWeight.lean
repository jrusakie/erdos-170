module

public import Ruler170.JetTangent
public import Ruler170.JetVNeg
public import Ruler170.JetVPos
public import Ruler170.JetPNeg
public import Ruler170.JetPPos

/-!
# An integer upper bound for the scalar form

Each active pulse is evaluated once at the right endpoint. Its own
coefficient count determines its rounding allowance, also for the triple
product. The two integer bounds are combined at the common scale S cubed.
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

def pulseUpper (p : Pulse) : ℤ :=
  if p.1 ≤ B then compute (B-p.1) p.2 0 + 4^p.2.length else 0

def upperAtOne : Train → ℤ
  | [] => 0
  | p::u => pulseUpper p + upperAtOne u

theorem pulse_le (p : Pulse) : atom p 1 ≤ (pulseUpper p:ℝ) := by
  have I : edge p.1 ≤ 1 ↔ p.1 ≤ B := by rw [← edge_end,edge_le]
  by_cases a : p.1 ≤ B
  · have L : edge (B-p.1) ≤ 2 := by
      rw [edge_sub a,edge_end]
      linarith only [edge_pos p.1]
    have H := compute_error L p.2 0
    rw [edge_sub a,edge_end] at H
    simp only [atom,pulseUpper,I,a,ite_true,E_eq,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
    linarith only [(abs_le.mp H).1]
  simp [atom,pulseUpper,I,a]

theorem read_le_upper (u : Train) : read u 1 ≤ (upperAtOne u:ℝ) := by
  induction u with
  | nil => simp [read_nil,upperAtOne]
  | cons p u ih =>
    rw [read_cons,upperAtOne,Int.cast_add]
    exact add_le_add (pulse_le p) ih

/-- At one, a negative first argument kills the first factor. Otherwise
the second argument is at most one, so truncation retains every active pulse. -/
theorem inner_crop (u v : Train) :
    read (mix u (gather (crop B v))) 1 = read (mix u v) 1 := by
  rw [← train_conv,← train_conv,conv,conv]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  change read u x * read (gather (crop B v)) (1-x) = read u x * read v (1-x)
  rw [read_gather]
  rcases lt_or_ge x 0 with l|l
  · have Z : read u x = 0 := by simpa [evalT] using vanishes u 1 x l
    rw [Z,zero_mul,zero_mul]
  rw [read_crop (by rw [edge_end]; linarith only [l] : 1-x ≤ edge B)]

def formPair : Track := (pairTrack vNeg pPos).cut B

def formTriple : Track :=
  ((Track.start vPos).times ((pairTrack pPos pNeg).cut B).collect).cut B

theorem formPair_close {u : Train} (h : formPair.test u = true) :
    |evalT u (S*S) 1 - corr dual.val slope.val 0| ≤ 3e-69 := by
  have P := corr_close v_good p_good (by norm_num : (0:ℝ) ≤ 1)
  rw [add_zero,vNeg_eq,pPos_eq] at P
  rw [evalT_agree formPair u h]
  change |evalT (crop B (mix vNeg pPos)) (S*S) 1 - corr dual.val slope.val 0| ≤ 3e-69
  rw [evalT,read_crop edge_end.ge]
  exact P

theorem formTriple_close {v : Train} (h : formTriple.test v = true) :
    |evalT v (S*(S*S)) 1 -
      conv dual.val (conv slope.val (fun x ↦ slope.val (1-x))) 1| ≤ 5e-68 := by
  have H := (near v_good false).error ((near p_good false).compose (near p_good true))
    (by norm_num : (1:ℝ) ≤ 2)
  rw [vPos_eq,pPos_eq,pNeg_eq] at H
  rw [evalT_agree formTriple v h]
  change |evalT (crop B (mix vPos (gather (crop B (mix pPos pNeg))))) (S*(S*S)) 1 -
    conv dual.val (conv slope.val (fun x ↦ slope.val (1-x))) 1| ≤ 5e-68
  rw [evalT,read_crop edge_end.ge,inner_crop]
  exact H.trans (by norm_num)

def formUpper (u v : Train) : ℤ := S * upperAtOne u + upperAtOne v

theorem combined_upper (u v : Train) :
    evalT u (S*S) 1 + evalT v (S*(S*S)) 1 ≤ (formUpper u v:ℝ) / 1e270 := by
  rw [← evalT_scale_S u (S*S) 1,evalT,evalT,← add_div,read_scale,
    show ((S*(S*S):ℤ):ℝ) = 1e270 by norm_num [S],formUpper,Int.cast_add,Int.cast_mul]
  exact div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (read_le_upper u) S_pos.le)
      (read_le_upper v)) (by norm_num)

theorem form_upper {u v : Train} (p : formPair.test u = true) (q : formTriple.test v = true) :
    form dual.val slope.val ≤ (formUpper u v:ℝ) / 1e270 + 1e-66 := by
  rw [form_eq]
  linarith only [combined_upper u v,(abs_le.mp (formPair_close p)).1,
    (abs_le.mp (formTriple_close q)).1]

theorem weight_bridge {u v : Train} (p : formPair.test u = true) (q : formTriple.test v = true)
    (bound : formUpper u v ≤ -(2301*10^267) - 10^204) :
    2.301 ≤ -form dual.val slope.val := by
  have L : (formUpper u v:ℝ) ≤ -(2301*10^267) - 10^204 := by exact_mod_cast bound
  have D := div_le_div_of_nonneg_right L (by norm_num : (0:ℝ) ≤ 1e270)
  have E := (form_upper p q).trans (add_le_add_left D 1e-66)
  have F : form dual.val slope.val ≤ -2.301 := E.trans (by
    rw [show (267:ℕ) = 200+67 by decide,pow_add]
    norm_num)
  linarith only [F]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.read_le_upper
#print axioms Ruler170.Jets.inner_crop
#print axioms Ruler170.Jets.form_upper
#print axioms Ruler170.Jets.weight_bridge
