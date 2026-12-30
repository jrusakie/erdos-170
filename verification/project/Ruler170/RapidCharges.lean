module

public import Ruler170.RapidBeam

/-! Lecturas enteras para la corrección escalar. Las dos convoluciones se
truncan a la derecha de 1 después de multiplicar. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

def massPair : Track := (pairTrack vNeg hPos).cut B

def massTriple : Track :=
  ((Track.start vPos).times ((pairTrack hPos hNeg).cut B).collect).cut B

def joint (u v : Train) : Train := scale cA u ++ v

theorem pair_mass {u : Train} (h : massPair.test u = true) :
    |evalT u (S*S) 1 - pair dual.val seed.val| ≤ 1e-85 := by
  have P := (Sharp.tight v_good true).error (Sharp.tight h_good false)
    (by norm_num : (1:ℝ) ≤ 2)
  change |evalT (mix (source dual true false) (source forward false false)) (S*S) 1 -
    conv (fun x ↦ dual.val (1-x)) forward.val 1| ≤ _ at P
  have c := corr_eq dual.val forward.val 0
  rw [add_zero] at c
  rw [← c,vNeg_eq,hPos_eq,seed_eq] at P
  rw [evalT_agree massPair u h]
  change |evalT (crop B (mix vNeg hPos)) (S*S) 1 - pair dual.val seed.val| ≤ 1e-85
  rw [evalT,read_crop edge_end.ge]
  simp only [corr,add_zero] at P
  exact P.trans (by norm_num)

theorem triple_mass {v : Train} (h : massTriple.test v = true) :
    |evalT v (S*(S*S)) 1 - triple dual.val seed.val seed.val| ≤ 1e-83 := by
  have H := (Sharp.tight v_good false).error
    ((Sharp.tight h_good false).compose (Sharp.tight h_good true))
    (by norm_num : (1:ℝ) ≤ 2)
  rw [vPos_eq,hPos_eq,hNeg_eq] at H
  have T : triple dual.val seed.val seed.val =
      conv dual.val (conv seed.val (fun x ↦ seed.val (1-x))) 1 := by
    have e := form_eq dual.val seed.val
    simp only [form,corr,add_zero,pair] at e
    exact add_left_cancel e
  rw [T,← seed_eq,evalT_agree massTriple v h]
  change |evalT (crop B (mix vPos (gather (crop B (mix hPos hNeg))))) (S*(S*S)) 1 -
    conv dual.val (conv forward.val (fun x ↦ forward.val (1-x))) 1| ≤ 1e-83
  rw [evalT,read_crop edge_end.ge,inner_crop]
  exact H.trans (by norm_num)

theorem joint_close {u v : Train} (a : massPair.test u = true) (b : massTriple.test v = true) :
    |evalT (joint u v) (S*(S*S)) 1 -
      (a₀*pair dual.val seed.val + triple dual.val seed.val seed.val)| ≤ 1e-82 := by
  have H : evalT (joint u v) (S*(S*S)) 1 =
      a₀ * evalT u (S*S) 1 + evalT v (S*(S*S)) 1 := by
    rw [joint,evalT_add,evalT,read_scale,Int.cast_mul,← div_mul_div_comm,cA_eq]
    rfl
  rw [H,add_sub_add_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pair_mass a) (abs_nonneg _))
    (triple_mass b)).trans (by norm_num [a₀])

def boundQ (u : Train) : ℚ := (upperAtOne u:ℚ) / 10^270

theorem bid (u : Train) :
    evalT u (S*(S*S)) 1 ≤ (boundQ u:ℝ) := by
  rw [evalT,boundQ,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,
    show ((S*(S*S):ℤ):ℝ) = 10^270 by
      rw [show (270:ℕ) = 135+135 by decide,pow_add]
      norm_num [S]]
  exact div_le_div_of_nonneg_right (read_le_upper u) (by positivity)

theorem both_bids {u v : Train} (a : massPair.test u = true) (b : massTriple.test v = true)
    {z : ℚ} (upper : boundQ (joint u v) ≤ z + 6e-76)
    (lower : boundQ (scale (-1) (joint u v)) ≤ -z + 6e-76) :
    |a₀*pair dual.val seed.val + triple dual.val seed.val seed.val - (z:ℝ)| ≤ 6.01e-76 := by
  have P := (bid _).trans ((Rat.cast_le (K := ℝ)).mpr upper)
  have Q := (bid _).trans ((Rat.cast_le (K := ℝ)).mpr lower)
  simp only [Rat.cast_add,Rat.cast_neg,Rat.cast_ofScientific] at P Q
  have E : evalT (scale (-1) (joint u v)) (S*(S*S)) 1 =
      -evalT (joint u v) (S*(S*S)) 1 := by
    rw [evalT,evalT,read_scale,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div]
  rw [E] at Q
  rw [abs_le]
  constructor <;> linarith only [P,Q,abs_le.mp (joint_close a b)]

end
end Ruler170.Jets
#print axioms Ruler170.Jets.joint_close
#print axioms Ruler170.Jets.both_bids
