module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import AutocorrRulers.CarryFolding

/-! # A single Ruzsa prime for each target length -/

@[expose] public section
open Filter
open scoped Real
namespace Short170

theorem growing : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- After the seed span s and any auxiliary lower bound P are fixed, a single
prime supplies the right scale. No effective prime threshold is used. -/
theorem prime_scale (s P : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ P < p ∧ (s+1)*p^2 ≤ N ∧ N < (s+2)*p^2 := by
  let a := Real.sqrt ((s:ℝ)+1)
  let b := Real.sqrt ((s:ℝ)+2)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hd : 0 < b/a-1 := sub_pos.mpr ((one_lt_div ha).mpr hab)
  have hg := growing.atTop_div_const hb
  filter_upwards [hg.eventually (Nat.eventually_exists_prime_mem_Ioc hd),
    hg.eventually (eventually_ge_atTop (P:ℝ))] with N h hP
  obtain ⟨p,hp,hlo,hhi⟩ := h
  have hq : (P:ℝ)<p := hP.trans_lt hlo
  refine ⟨p,hp,by exact_mod_cast hq,?_,?_⟩
  · have hu : (p:ℝ)*a ≤ Real.sqrt N := by
      apply (le_div_iff₀ ha).mp
      apply hhi.trans_eq
      field_simp
      ring
    have h := pow_le_pow_left₀ (by positivity) hu 2
    unfold a at h
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_comm] at h
    exact_mod_cast h
  · have hl := (div_lt_iff₀ hb).mp hlo
    have h := pow_lt_pow_left₀ hl (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    unfold b at h
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_comm] at h
    exact_mod_cast h

theorem overhead {p a : ℕ} (hp : (8*a+1)^2 < p) :
    a*(4*(p.sqrt+1)) ≤ p := by
  have hu : 8*a+1 ≤ p.sqrt := Nat.le_sqrt'.mpr hp.le
  calc
    _ ≤ 8*a*p.sqrt := by nlinarith
    _ ≤ p.sqrt^2 := by nlinarith
    _ ≤ _ := Nat.sqrt_le' _
end Short170
