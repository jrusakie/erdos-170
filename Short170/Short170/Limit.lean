module

public import Short170.Minimum
public import Short170.Product

/-! # The whole sequence converges -/

@[expose] public section
open Erdos170 Filter AutocorrRulers.CarryFolding
open scoped Topology Real
namespace Short170

noncomputable def cost (n : ℕ) : ℝ := (F n:ℝ) / √n
def bounds : Set ℝ := {x | ∀ᶠ n in atTop, cost n ≤ x}
noncomputable def C : ℝ := sInf bounds

theorem seed (s : ℕ) (hs : 0 < s) : ((F s:ℝ)+5) / √s ∈ bounds := by
  obtain ⟨A,hA,hc⟩ := minimizer s
  rw [← hc]
  change ∀ᶠ n in atTop, cost n ≤ _
  filter_upwards [all_spans hs hA,eventually_gt_atTop 0] with n h hn
  obtain ⟨B,hB,hu⟩ := h
  exact (div_le_div_of_nonneg_right (by exact_mod_cast F_le hn hB : (F n:ℝ) ≤ B.card)
    (Real.sqrt_nonneg _)).trans hu

theorem inhabited : bounds.Nonempty := ⟨_,seed 1 Nat.one_pos⟩

theorem lower (x : ℝ) (h : x ∈ bounds) : 0 ≤ x := by
  obtain ⟨n,hn⟩ := (show ∀ᶠ n in atTop, cost n ≤ x from h).exists
  exact le_trans (by unfold cost; positivity : 0 ≤ cost n) hn

theorem nonnegative : 0 ≤ C := le_csInf inhabited lower

theorem convergence : Tendsto cost atTop (𝓝 C) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    have hsmall : Tendsto (fun n : ℕ => 5 / Real.sqrt n) atTop (𝓝 (0:ℝ)) :=
      tendsto_const_nhds.div_atTop growing
    filter_upwards [eventually_gt_atTop 0,hsmall.eventually_lt_const (sub_pos.mpr hl)]
      with n hn h
    have hb : C ≤ (F n + 5:ℝ)/Real.sqrt n :=
      csInf_le ⟨0,fun _ => lower _⟩ (seed n hn)
    rw [add_div] at hb
    unfold cost
    linarith
  · intro u hu
    obtain ⟨x,hx,hxu⟩ := exists_lt_of_csInf_lt inhabited hu
    exact (show ∀ᶠ n in atTop, cost n ≤ x from hx).mono fun _ h => h.trans_lt hxu

theorem squared_limit :
    Tendsto (fun n : ℕ => (F n:ℝ)^2/n) atTop (𝓝 (C^2)) := by
  simpa only [cost,div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using convergence.pow 2

end Short170
