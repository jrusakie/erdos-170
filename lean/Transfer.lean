module

public import FromMatchings
public import MatchingSample
public import MeasureGrid

@[expose] public section

/-! # Transfer from a dominated autocorrelation to complete restricted rulers -/

namespace SparseRulers

open MeasureTheory Finset

/-- With `D² q³` sites and windows of width `q³`, an interior row has a surplus
of at least `q/(2D²)` pairs in expectation. -/
private theorem grid_surplus {a q : ℝ} (ha : 1 < a) (hq : 1 < q) (ht : 2*a ≤ q^3) :
    q + q/(2*a) ≤ a/q^2 * (q^3*(q^3-1)/((a-1)*q^3)) := by
  have ha' : 0 < a := by linarith
  have hq' : 0 < q := by linarith
  field_simp [ha'.ne', hq'.ne', sub_pos.mpr ha]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ a+1 by linarith), ht, ha, hq',
    pow_pos hq' 3]

set_option maxHeartbeats 900000 in
/-- For every positive real tolerance and every threshold there is a larger span and a
complete ruler inside that span, at squared cost within the tolerance of the squared mass. -/
theorem feasible_to_rulers (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Feasible μ)
    {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ, IsRuler N A ∧
      (A.card : ℝ)^2 ≤ ((μ.real (Set.Icc 0 1))^2 + ε) * N := by
  let M := μ.real (Set.Icc 0 1)
  have hM : 0 ≤ M := measureReal_nonneg
  obtain ⟨s, hs, margin⟩ := exists_pos_of_margin (f := fun s ↦ (M+s+6*Real.sqrt (7*s))^2)
    (c := M^2+ε) (by fun_prop) (by simpa using hε)
  obtain ⟨D, hD⟩ := exists_nat_gt (max 2 (2/s))
  have hD2 : (2:ℝ) < D := (le_max_left ..).trans_lt hD
  have hDs : 2 / s < D := (le_max_right ..).trans_lt hD
  have hD0 : 0 < (D:ℝ) := by linarith
  have hDsq : 1 < (D:ℝ)^2 := by nlinarith
  have hDnat : 1 < D^2 := by exact_mod_cast hDsq
  let K := (M+s)/s
  have hK : 0 < K := by dsimp [K]; positivity
  let R := 48*(D:ℝ)^8*M^2 + 4*(D:ℝ)^7*M^3
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 + 2*(D:ℝ)^2 + D*M + K*R/s + 5/s)
  obtain ⟨q, hqQ, hqprime⟩ := Nat.exists_infinite_primes Q
  letI : Fact q.Prime := ⟨hqprime⟩
  have hq : 1 < (q:ℝ) := by exact_mod_cast hqprime.one_lt
  have hq0 : 0 < (q:ℝ) := by linarith
  have hqbig := hQ.trans_le (Nat.cast_le (α := ℝ) |>.mpr hqQ)
  have hnons : 0 ≤ K*R/s := by positivity
  have hDM : 0 ≤ (D:ℝ)*M := by positivity
  have h5 : 0 < 5/s := by positivity
  have hqq : (q:ℝ) ≤ q^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg (q:ℝ))]
  let t := q^3
  let k := (D^2-1)*t
  let n := k+t
  have ht0 : 0 < t := pow_pos hqprime.pos 3
  have hk0 : 0 < k := Nat.mul_pos (by omega) ht0
  have hn0 : 0 < n := add_pos hk0 ht0
  have htR : (t:ℝ) = (q:ℝ)^3 := Nat.cast_pow ..
  have hkR : (k:ℝ) = ((D:ℝ)^2-1)*q^3 := by simp [k, Nat.cast_sub hDnat.le, htR]
  have hnR : (n:ℝ) = (D:ℝ)^2*q^3 := by simp [n, hkR, htR]; ring
  have hscale : 0 < (D:ℝ)*q^2 := by positivity
  let P := (D:ℝ)*M/q
  let δ := (q:ℝ)/(2*D^2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hP1 : P ≤ 1 := (div_le_one hq0).mpr (by linarith only [hqbig, hnons, h5, hDsq])
  obtain ⟨w, hw, hmass, hcorr⟩ := MeasureGrid.window_masses μ hμ hk0 ht0
  let p i := ((D:ℝ)/q)*w i
  have hmax i : p i ≤ P := by
    dsimp [p, P]
    calc
      _ ≤ ((D:ℝ)/q)*M := mul_le_mul_of_nonneg_left (hw i).2 (by positivity)
      _ = _ := by ring
  have hp i : 0 ≤ p i ∧ p i ≤ 1 := ⟨mul_nonneg (by positivity) (hw i).1, (hmax i).trans hP1⟩
  let good := Finset.Icc 1 (k-t)
  have htk : t ≤ k := by simpa [k] using Nat.mul_le_mul_right t (show 1 ≤ D^2-1 by omega)
  have hgood : good ⊆ range n := fun i hi ↦ mem_range.mpr (by
    have hh := (mem_Icc.mp hi).2; dsimp [n]; omega)
  have hμd d (hd : d ∈ good) : q+δ ≤ ∑ i ∈ range (n-d), p i * p (i+d) := by
    have hband : d+t ≤ k+1 := by have := (mem_Icc.mp hd).2; omega
    have hlow := mul_le_mul_of_nonneg_left (hcorr d hband)
      (sq_nonneg ((D:ℝ)/q))
    calc
      _ ≤ ((D:ℝ)/q)^2 * ((t:ℝ)*(t-1)/k) := by
        rw [div_pow, htR, hkR]
        exact grid_surplus hDsq hq (by linarith only [hqbig, hDM, hnons, h5, hqq])
      _ ≤ _ := hlow.trans_eq (by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp [p]; ring)
  obtain ⟨B, hB, J, hJ, hc, edges, hlen⟩ := MatchingSample.select_rows n q hn0 good hgood
    (fun d hd ↦ (mem_Icc.mp hd).1) p (fun i _ ↦ hp i) hP (fun i _ ↦ hmax i) hδ hscale hK hμd
  have hcost : (∑ i ∈ range n, p i) / ((D:ℝ)*q^2) ≤ M := by
    dsimp [p]
    rw [← mul_sum, div_le_iff₀ hscale]
    apply (mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ (D:ℝ)/q)).trans_eq
    rw [htR]
    field_simp
    ring
  have herr : 12*(n:ℝ)*P^2/δ^2 + 2*n*P^3/δ = R/q := by
    dsimp [P, δ, R]
    rw [hnR]
    field_simp
    ring
  have hsmall : K*(R/q) ≤ s := by
    have H : K*R/s ≤ q := by linarith only [hqbig, hDsq, hDM, h5]
    have H' := (div_le_iff₀ hs).mp H
    rw [← mul_div_assoc, div_le_iff₀ hq0]
    linarith only [H']
  rw [herr] at hc
  have hscore := hc.trans (add_le_add hcost hsmall)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hJG : (J.card:ℝ) ≤ good.card := by exact_mod_cast card_le_card hJ
  have hmiss0 : 0 ≤ ((good.card:ℝ)-J.card)/n := div_nonneg (sub_nonneg.mpr hJG) hn'.le
  rw [mul_div_assoc] at hscore
  have hsize : (B.card:ℝ)/((D:ℝ)*q^2) ≤ M+s := by linarith only [hscore, mul_nonneg hK.le hmiss0]
  have hmiss : ((good.card:ℝ)-J.card)/n ≤ s := by
    have H : K * (((good.card:ℝ)-J.card)/n) ≤ M+s := by
      linarith only [hscore, (by positivity : 0 ≤ (B.card:ℝ)/((D:ℝ)*q^2))]
    exact le_of_mul_le_mul_left (H.trans_eq (by dsimp [K]; field_simp)) hK
  have hgoodCard : good.card = k-t := by simp [good]
  have htail : 2 / (D:ℝ)^2 ≤ s := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ hs).mp hDs
    nlinarith only [h, mul_nonneg hs.le (show 0 ≤ (D:ℝ)^2-D by
      nlinarith only [sq_nonneg ((D:ℝ)-1), hD2])]
  have hfrac : 1 - J.card/(n:ℝ) ≤ s+s := by
    have hsplit : 1 - J.card/(n:ℝ) = ((good.card:ℝ)-J.card)/n + 2/(D:ℝ)^2 := by
      rw [hgoodCard, Nat.cast_sub htk, htR, hkR, hnR]
      field_simp
      ring
    rw [hsplit]
    exact add_le_add hmiss htail
  have qtwo : (2:ℝ) ≤ q := by exact_mod_cast hqprime.two_le
  have hproj : ((q:ℝ)+1)/(q*(q-1)) + (q+1)/(q:ℝ)^3 ≤ 4/q := by
    have h1 : ((q:ℝ)+1)/(q*(q-1)) ≤ 3/q := by
      apply (div_le_div_iff₀ (mul_pos hq0 (sub_pos.mpr hq)) hq0).mpr
      nlinarith only [mul_nonneg hq0.le (sub_nonneg.mpr qtwo)]
    have h2 : ((q:ℝ)+1)/q^3 ≤ 1/q := by
      apply (div_le_div_iff₀ (by positivity) hq0).mpr
      nlinarith [mul_nonneg hq0.le (show (0:ℝ) ≤ q^2-q-1 by nlinarith [sq_nonneg ((q:ℝ)-2)])]
    linarith only [h1, h2, show (3:ℝ)/q + 1/q = 4/q by ring]
  have hfinal : (5:ℝ)/q ≤ s := by
    apply (div_le_iff₀ hq0).mpr
    have h : 5/s < q := by linarith only [hqbig, hDsq, hDM, hnons]
    linarith only [(div_lt_iff₀ hs).mp h]
  have hN : 5/(n:ℝ) ≤ s := by
    apply le_trans _ hfinal
    apply div_le_div_of_nonneg_left (by norm_num) hq0
    rw [hnR]
    exact hqq.trans (le_mul_of_one_le_left (by positivity) hDsq.le)
  apply rulers_of_matchings hn0 B J hB (hJ.trans hgood) edges hlen (m := M+s) (e := 3*s) _ _ _ L
  · have hroot : Real.sqrt ((n:ℝ)*q) = D*q^2 := by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos hscale).mpr
      rw [hnR]; ring
    rwa [hroot]
  · linarith only [hfrac, hproj, hfinal, show (4:ℝ)/q ≤ 5/q by gcongr; norm_num]
  · apply lt_of_le_of_lt _ margin
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    gcongr
    linarith only [hN]

/-- Rational-cost interface for a feasible measure of a specified squared mass. -/
theorem hasSquaredCost_of_feasible (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : Feasible μ)
    {c : ℚ} (hc : (μ.real (Set.Icc 0 1))^2 ≤ c) {η : ℚ} (hη : 0 < η) :
    HasSquaredCost (c+η) := by
  intro L
  obtain ⟨N, hN, A, hA, ha⟩ := feasible_to_rulers μ hμ (by exact_mod_cast hη : (0:ℝ) < η) L
  refine ⟨N, hN, A, hA, (Rat.cast_le (K := ℝ)).mp ?_⟩
  push_cast
  exact ha.trans (mul_le_mul_of_nonneg_right (add_le_add_left hc _) (by positivity))

end SparseRulers

#print axioms SparseRulers.feasible_to_rulers
#print axioms SparseRulers.hasSquaredCost_of_feasible
