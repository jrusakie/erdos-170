module

public import Short170.Scores

/-! # Exact prices for strict rational tests -/

@[expose] public section
open Ruler170 Finset AutocorrRulers.Profile HeightProfile
namespace Short170

def RationalLeft {m : ℕ} (b : HeightProfile m) : Prop :=
  b.atomR=0 ∧ (∃ l : ℚ, b.atomL=l) ∧ ∀ i, ∃ x : ℚ, b.bins i=x

theorem rational {t : ℕ} (a : Fin (t^3) → ℕ) : RationalLeft (profile a) := by
  refine ⟨rfl,⟨3/(2*(t:ℚ))+1/(2*(t:ℚ)^2),?_⟩,fun i => ?_⟩
  · simp [profile,endpoint]
  · refine ⟨((root t:ℚ)+1)/(t:ℚ)^5*a i +
      (if last t ≤ i.val then 2/(3*(t:ℚ)^2) else 0),?_⟩
    split <;> simp_all [profile,unit,strip]

theorem total_strip {t : ℕ} (ht : 2 ≤ t) :
    (∑ i : Fin (t^3), if last t ≤ i.val then strip t else 0) = (2*(t:ℝ)-1)*strip t := by
  have hh : 2*t ≤ t^3 := by
    have := Nat.mul_le_mul_right t (show 2 ≤ t^2 by nlinarith)
    simpa only [pow_succ] using this
  have hf : (range (t^3)).filter (fun i => last t ≤ i) = Ico (last t) (t^3) := by
    ext x; simp [and_comm]
  have hl : t^3-last t=2*t-1 := by unfold last; omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if last t ≤ i then strip t else 0),
    ← sum_filter,hf,sum_const,Nat.card_Ico,nsmul_eq_mul,hl,Nat.cast_sub (by omega : 1 ≤ 2*t)]
  push_cast
  rfl

theorem price {t : ℕ} (ht : 2 ≤ t) {a : Fin (t^3) → ℕ} (ha : (∑ i,a i)=t^4) :
    (t:ℝ)*(profile a).mass = root t + 23/6 - 1/(6*(t:ℝ)) := by
  have h : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  simp only [HeightProfile.mass,profile,add_zero,sum_add_distrib,← mul_sum,
    ← Nat.cast_sum,ha,Nat.cast_pow,total_strip ht]
  unfold unit strip endpoint
  field_simp
  ring

end Short170
