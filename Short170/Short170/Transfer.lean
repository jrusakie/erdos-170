module

public import Short170.Limit
public import AutocorrRulers.TowerProof

/-! # The finite profile implication and a three-cell anchor -/
@[expose] public section
open Erdos170 Filter AutocorrRulers.Profile
open scoped Real
namespace Short170

theorem upper_profile {ν : ℕ} (hν : 2 ≤ ν) (b : HeightProfile ν)
    (hb : ∀ i e, 1 ≤ HeightProfile.CPlus b b i e) :
    C ≤ b.mass := by
  by_contra! h
  have hs : b.mass^2 < C^2 := pow_lt_pow_left₀ h b.mass_nonneg (by decide)
  let ε := (C^2 - b.mass^2)/2
  have he : 0 < ε := by dsimp [ε]; linarith
  have hl : b.mass^2+ε < C^2 := by dsimp [ε]; linarith
  obtain ⟨L,hL⟩ := eventually_atTop.1 (squared_limit.eventually_const_lt hl)
  obtain ⟨N,hn,A,hA,hc⟩ :=
    AutocorrRulers.Tower.erdos_170_autocorrelation_bound hν b hb ε he L
  have ha : (F N:ℝ) ≤ A.card := by exact_mod_cast F_le (Nat.zero_lt_of_lt hn) hA
  exact (not_le_of_gt (hL N hn.le)) ((div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2) (Nat.cast_nonneg N)).trans hc)

/-- Cell masses 1,1,2 with a left atom of mass 2, all in units of √3/6. -/
noncomputable def small : HeightProfile 3 where
  bins := fun i => if i.val=2 then Real.sqrt 3/3 else Real.sqrt 3/6
  atomL := Real.sqrt 3/3
  atomR := 0
  hbins := by intro i; split <;> positivity
  hatomL := by positivity
  hatomR := le_rfl

theorem small_test (i : Fin 3) (e : Fin 2) : 1 ≤ HeightProfile.CPlus small small i e := by
  fin_cases i <;> fin_cases e <;>
    norm_num [HeightProfile.CPlus,HeightProfile.binAt,small,Fin.sum_univ_succ] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem upper : C ≤ Real.sqrt 3 :=
  (upper_profile (by decide : 2 ≤ 3) small small_test).trans_eq (by
    norm_num [HeightProfile.mass,small,Fin.sum_univ_succ]
    ring)

end Short170
