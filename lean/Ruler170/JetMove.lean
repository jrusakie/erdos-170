module

public import Ruler170.JetRound

/-!
# Absolute translation error on the whole remaining interval
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

theorem increments {F D : ℝ → ℝ} (h : ∀ t, HasDerivAt F (D t) t)
    {x : ℝ} (p : 0 ≤ x) : ∃ t ∈ Icc 0 x, F x - F 0 = D t * x := by
  rcases p.eq_or_lt with rfl|e
  · exact ⟨0,⟨le_rfl,le_rfl⟩,by simp⟩
  have C : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt
  obtain ⟨t,tv,ft⟩ := exists_hasDerivAt_eq_slope F D e C.continuousOn (fun z _ ↦ h z)
  rw [sub_zero] at ft
  exact ⟨t,Ioo_subset_Icc_self tv,((eq_div_iff e.ne').mp ft).symm⟩

theorem move_error {h : ℕ} (a : edge h ≤ 2) (p : List ℤ) {x : ℝ} (u : x ∈ Icc (0:ℝ) 2) :
    |E (move h p) x - E p (x+edge h)| ≤ 8^p.length := by
  induction p generalizing x with
  | nil => simp [move,E,val]
  | cons c p ih =>
    let F (t : ℝ) := E (move h (c::p)) t - E (c::p) (t+edge h)
    let D (t : ℝ) := E (move h p) t - E p (t+edge h)
    have H (t : ℝ) : HasDerivAt F (D t) t := by
      have W := (E_D c p (t+edge h)).comp t ((hasDerivAt_id' t).add_const (edge h))
      rw [mul_one] at W
      exact (E_D (compute h (c::p) 0) _ _).sub W
    obtain ⟨t,v,q⟩ := increments H u.1
    have g : |F 0| ≤ 4^(p.length+1) := by
      dsimp only [F]
      rw [move,E_zero,zero_add,E_eq]
      exact compute_error a (c::p) 0
    have r : |D t| ≤ 8^p.length := ih ⟨v.1,v.2.trans u.2⟩
    change |F x| ≤ _
    rw [List.length_cons,← sub_add_cancel (F x) (F 0),q]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg u.1]
    refine (add_le_add (mul_le_mul r u.2 u.1 (by positivity)) g).trans ?_
    have J : (4:ℝ)^p.length ≤ 8^p.length :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [pow_succ,pow_succ]
    linarith only [J,pow_nonneg (by norm_num : (0:ℝ) ≤ 8) p.length]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.move_error
