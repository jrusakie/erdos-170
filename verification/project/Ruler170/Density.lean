module

public import Ruler170.Rare
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# An individual reading of the old signs on a set of density one

The exceptional count is at most twice a logarithm. This bound allows
infinitely many exceptions. Existence of a polynomial algorithm for
every individual sign is left open.
-/

@[expose] public section
open SparseRulers.Reference Finset Filter
open scoped Topology

namespace Ruler170.Bands

variable {B : ℕ → Option ℤ}

theorem log_count {d : ℕ} (d2 : 2 ≤ d) (r : Rare B d) (N : ℕ) :
    (misses (Balanced.signed B) N).card ≤ 2*Nat.log 2 N := by
  apply count_signs r
  have E := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  rw [pow_succ] at E
  unfold stop
  have := Nat.mul_le_mul_right (2^Nat.log 2 N) d2
  omega

theorem density {d : ℕ} (d2 : 2 ≤ d) (r : Rare B d) :
    Tendsto (fun N : ℕ => ((misses (Balanced.signed B) N).card:ℝ)/N) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero
  have u : Tendsto (fun N : ℕ => 2 * Real.logb 2 N / N) atTop (𝓝 0) := by
    simpa only [Function.comp_def,← mul_div_assoc,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have L : ((misses (Balanced.signed B) N).card:ℝ) ≤ 2*(Nat.log 2 N:ℝ) := by
    exact_mod_cast log_count d2 r N
  exact L.trans (mul_le_mul_of_nonneg_left (by simpa using Real.natLog_le_logb N 2) (by norm_num))

structure Reading (B : ℕ → Option ℤ) : Prop where
  entry : ∀ n k, B n = some k → k = (Arithmetic.u n:ℤ)
  digit : ∀ n k, Balanced.signed B n = some k → k = Arithmetic.delta n
  sparse : Rare B
  initialSigns : ∀ n < 331, Balanced.signed B n = some (sign n)
  intervals : ∀ k N, N < stop k → (misses (Balanced.signed B) N).card ≤ 2*k
  exceptions : ∀ N, (misses (Balanced.signed B) N).card ≤ 2*Nat.log 2 N
  negligible : Tendsto (fun N : ℕ => ((misses (Balanced.signed B) N).card:ℝ)/N) atTop (𝓝 0)

theorem reading (E : Envelope) (p : Stationary.Places rulerConstant)
    {A : ℕ → ℝ} (h : ∀ n, |A n-rulerConstant| < (1/2:ℝ)^n) :
    Reading (read A) := by
  have e := known E p h
  have r := rare h
  refine ⟨e,?_,r,?_,fun _ _ => count_signs r,log_count (by decide) r,density (by decide) r⟩
  · intro n k u
    unfold Balanced.signed at u
    split at u
    · rename_i i j f g
      rw [← Option.some.inj u,e n i f,e (n+1) j g]
      rfl
    contradiction
  intro n hn
  simp only [Balanced.signed,read,ite_eq_left hn.le,ite_eq_left (show n+1 ≤ 331 from hn),sign]

end Ruler170.Bands

#print axioms Ruler170.Bands.density
#print axioms Ruler170.Bands.reading
