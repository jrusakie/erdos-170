module

public import Profiles.Stability
public import Profiles.Recovery

/-!
# Realizing any prescribed feasible profile along every integer length
-/
@[expose] public section
open Filter MeasureTheory
open scoped Topology Classical
namespace SparseRulers.Profiles

theorem progress {P : ℕ → ℕ → Prop} (hp : ∀ i, ∀ᶠ n in atTop, P i n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ n in atTop, P (k n) n := by
  let k (n : ℕ) := Nat.findGreatest (fun i ↦ P i n) n
  refine ⟨k,tendsto_atTop.mpr ?_,?_⟩
  · intro i
    filter_upwards [hp i,eventually_ge_atTop i] with n hn hi
    exact Nat.le_findGreatest (P:=fun j ↦ P j n) hi hn
  · filter_upwards [hp 0] with n hn
    exact Nat.findGreatest_spec (P:=fun j ↦ P j n) (Nat.zero_le n) hn

theorem all_spans (μ : FiniteMeasure ℝ) (hμ : Feasible (μ : Measure ℝ)) :
    ∃ B : ℕ → Finset ℕ, (∀ n, IsRuler n (B n) ∧ (B n).Nonempty) ∧
      Tendsto (fun n ↦ empirical n (B n)) atTop (𝓝 μ) := by
  obtain ⟨s,A,hs,ha,hw⟩ := realize μ hμ
  obtain ⟨k,hk,hz⟩ := progress (P:=fun i n ↦ ∃ B, Zoom (s i) n (A i) B)
    (fun i ↦ eventually_zoom (ha i).1 _ (ha i).2)
  have pick (n : ℕ) : ∃ B, (IsRuler n B ∧ B.Nonempty) ∧
      ((0 < n ∧ ∃ D, Zoom (s (k n)) n (A (k n)) D) → Zoom (s (k n)) n (A (k n)) B) := by
    by_cases h : 0 < n ∧ ∃ D, Zoom (s (k n)) n (A (k n)) D
    · obtain ⟨hn,B,hB⟩ := h
      obtain ⟨x,hx,_⟩ := hB.1.2 n hn le_rfl
      exact ⟨B,⟨hB.1,x,hx⟩,fun _ ↦ hB⟩
    · obtain ⟨B,hB⟩ := Reference.rulers_nonempty n
      exact ⟨B,(Reference.mem_rulers_iff ..).mp hB,fun he ↦ (h he).elim⟩
  choose B hB using pick
  refine ⟨B,fun n ↦ (hB n).1,zoom_converges (hs.comp hk) (A:=A ∘ k)
    (fun i ↦ ha (k i)) (hw.comp hk) ?_⟩
  filter_upwards [hz,eventually_gt_atTop 0] with n h hn
  exact (hB n).2 ⟨hn,h⟩

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.all_spans
