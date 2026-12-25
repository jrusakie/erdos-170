/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Adapted for this local check. Use the completed instance of 170 and add
   proofs for the mark budget, the dual limit and the negated statement. -/
module

public import FormalConjecturesUtil
public import Ruler170

@[expose] public section

namespace SparseRuler

/-- A ruler is described by its list of *segment lengths* (gaps) `g`, so that its marks are
the partial sums $0 = m_0 < m_1 < \cdots < m_n = L$, where $n$ (`g.length`) is the number of
segments and $L$ (`g.sum`) is the length. -/
def marks (g : List ℕ) : Finset ℕ :=
  (Finset.range (g.length + 1)).image (fun i => (g.take i).sum)

/-- A ruler is *complete* (a perfect ruler) if its marks form a difference basis for
$\{0, 1, \ldots, L\}$, i.e. every distance $k \le L$ is the difference of two marks. This is
`Finset.IsDifferenceBasis` applied to the marks. -/
def IsComplete (g : List ℕ) : Prop :=
  (marks g).IsDifferenceBasis (Finset.range (g.sum + 1))

/-- A complete ruler is *minimal* if no complete ruler of the same length $L$ has fewer marks
(equivalently, fewer segments). -/
def IsMinimal (g : List ℕ) : Prop :=
  IsComplete g ∧ ∀ g' : List ℕ, IsComplete g' → g'.sum = g.sum → g.length ≤ g'.length

/-- A complete ruler is *maximal* if no complete ruler with the same number of marks
(equivalently, the same number of segments) has greater length. -/
def IsMaximal (g : List ℕ) : Prop :=
  IsComplete g ∧ ∀ g' : List ℕ, IsComplete g' → g'.length = g.length → g'.sum ≤ g.sum

/-- A ruler is *optimal* if it is both minimal and maximal. -/
def IsOptimal (g : List ℕ) : Prop := IsMinimal g ∧ IsMaximal g

/-- The *Wichmann ruler* $W(r, s)$ [Wi63], given by its segment-length sequence
$$1^r,\; (r+1),\; (2r+1)^r,\; (4r+3)^s,\; (2r+2)^{r+1},\; 1^r,$$
where $a^b$ denotes $b$ consecutive segments of length $a$. -/
def wichmannGaps (r s : ℕ) : List ℕ :=
  List.replicate r 1 ++ [r + 1] ++ List.replicate r (2 * r + 1) ++
    List.replicate s (4 * r + 3) ++ List.replicate (r + 1) (2 * r + 2) ++ List.replicate r 1

/-- The Wichmann ruler $W(r, s)$ has $4r + s + 2$ segments, hence $4r + s + 3$ marks [Wi63]. -/
@[category API, AMS 5]
lemma wichmannGaps_length (r s : ℕ) : (wichmannGaps r s).length = 4 * r + s + 2 := by
  simp only [wichmannGaps, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

/-- The Wichmann ruler $W(r, s)$ has length $4r(r + s + 2) + 3(s + 1)$ [Wi63]. -/
@[category API, AMS 5]
lemma wichmannGaps_sum (r s : ℕ) :
    (wichmannGaps r s).sum = 4 * r * (r + s + 2) + 3 * (s + 1) := by
  simp only [wichmannGaps, List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil,
    smul_eq_mul]
  ring

/-- The precise proposition in the pinned Google file. -/
def WichmannStatement : Prop :=
    ∃ N : ℕ, ∀ g : List ℕ, IsOptimal g → N < g.sum →
      ∃ r s : ℕ, g = wichmannGaps r s ∨ g = (wichmannGaps r s).reverse

open Erdos170 Filter
open scoped Topology

/-!
A gap of zero is allowed by the official types. We therefore first prove only
an *inequality* on the number of marks. Equality for optimal lists will follow.
-/

theorem marks_bounded (g : List ℕ) :
    marks g ⊆ Finset.range (g.sum + 1) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  have he : (g.take i).sum + (g.drop i).sum = g.sum := by
    rw [← List.sum_append, List.take_append_drop]
  exact Finset.mem_range.mpr (by omega)

theorem complete_iff (g : List ℕ) :
    IsComplete g ↔ marks g ∈ PerfectRulersLengthN g.sum := by
  rw [IsComplete, Finset.isDifferenceBasis_iff, PerfectRulersLengthN,
    Finset.mem_filter, Finset.mem_powerset, and_iff_right (marks_bounded g)]
  constructor
  · intro h d hd
    obtain ⟨x,hx,y,hy,he⟩ := h d hd
    exact ⟨y,hy,x,hx,he.symm⟩
  · intro h d hd
    obtain ⟨x,hx,y,hy,he⟩ := h d hd
    exact ⟨y,hy,x,hx,he.symm⟩

theorem append_mark (g : List ℕ) (d : ℕ) :
    marks (g ++ [d]) = insert (g.sum + d) (marks g) := by
  unfold marks
  rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.image_insert]
  have h : (g ++ [d]).take (g.length + 1) = g ++ [d] :=
    List.take_of_length_le (by simp)
  rw [h, List.sum_append, List.sum_singleton]
  apply congrArg (insert (g.sum + d))
  apply Finset.image_congr
  intro i hi
  dsimp only
  rw [List.take_append_of_le_length (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

/-- Delete the largest mark, then append the last gap in the reverse step. -/
theorem encode (A : Finset ℕ) (N : ℕ) (hz : 0 ∈ A) (hn : N ∈ A)
    (hb : ∀ a ∈ A, a ≤ N) :
    ∃ g : List ℕ, marks g = A ∧ g.sum = N ∧ g.length + 1 = A.card := by
  induction N using Nat.strong_induction_on generalizing A with
  | ind N ih =>
    by_cases h0 : N = 0
    · subst N
      have ha : A = {0} := by
        ext a
        simp only [Finset.mem_singleton]
        exact ⟨fun h => Nat.eq_zero_of_le_zero (hb a h), fun h => h.symm ▸ hz⟩
      subst A
      exact ⟨[], by simp [marks], rfl, rfl⟩
    let B := A.erase N
    have hz' : 0 ∈ B := Finset.mem_erase.mpr ⟨Ne.symm h0,hz⟩
    let M := B.max' ⟨0,hz'⟩
    have hm : M ∈ B := Finset.max'_mem _ _
    have hmn : M < N :=
      lt_of_le_of_ne (hb M (Finset.mem_of_mem_erase hm)) (Finset.mem_erase.mp hm).1
    obtain ⟨g,hg,hs,hl⟩ := ih M hmn B hz' hm (fun a ha => Finset.le_max' _ _ ha)
    refine ⟨g ++ [N-M], ?_, ?_, ?_⟩
    · rw [append_mark,hg,hs,Nat.add_sub_of_le hmn.le]
      exact Finset.insert_erase hn
    · rw [List.sum_append,List.sum_singleton,hs,Nat.add_sub_of_le hmn.le]
    · rw [List.length_append,List.length_singleton,hl]
      exact Finset.card_erase_add_one hn

theorem short {N : ℕ} {A : Finset ℕ} (h : A ∈ PerfectRulersLengthN N) :
    F N ≤ A.card :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A,h,rfl⟩)

theorem optimal_set (N : ℕ) :
    ∃ A ∈ PerfectRulersLengthN N, A.card = F N :=
  Finset.mem_image.mp (Finset.min'_mem _ _)

theorem optimal_list (N : ℕ) :
    ∃ g : List ℕ, IsComplete g ∧ g.sum = N ∧ g.length + 1 = F N := by
  obtain ⟨A,hA,hc⟩ := optimal_set N
  obtain ⟨hz,hn⟩ := endpoints hA
  obtain ⟨g,hg,hs,hl⟩ := encode A N hz hn ((membership ..).mp hA).1.1
  exact ⟨g,(complete_iff g).mpr (by rw [hg,hs]; exact hA),hs,hl.trans hc⟩

theorem size_bounds {g : List ℕ} (hg : IsComplete g) :
    F g.sum ≤ (marks g).card ∧ (marks g).card ≤ g.length + 1 := by
  refine ⟨short ((complete_iff g).mp hg),?_⟩
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem minimal_iff (g : List ℕ) :
    IsMinimal g ↔ IsComplete g ∧ g.length + 1 = F g.sum := by
  constructor
  · intro h
    obtain ⟨a,ha,hs,hl⟩ := optimal_list g.sum
    exact ⟨h.1, le_antisymm (hl ▸ Nat.succ_le_succ (h.2 a ha hs))
      ((size_bounds h.1).1.trans (size_bounds h.1).2)⟩
  · rintro ⟨hg,he⟩
    refine ⟨hg,fun a ha hs => ?_⟩
    have h := (size_bounds ha).1.trans (size_bounds ha).2
    rw [hs,← he] at h
    omega

/-- Extending at the right costs at most one mark. No lower bound on
    F(N+1) in terms of F(N) is assumed. -/
theorem step (N : ℕ) : F (N+1) ≤ F N + 1 := by
  obtain ⟨A,hA,hc⟩ := optimal_set N
  have hz := (endpoints hA).1
  simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset] at hA
  have hi : insert (N+1) A ∈ PerfectRulersLengthN (N+1) := by
    simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · exact Finset.insert_subset (by simp) (hA.1.trans (Finset.range_mono (by omega)))
    · intro d hd
      by_cases he : d = N+1
      · exact ⟨0,Finset.mem_insert_of_mem hz,N+1,Finset.mem_insert_self ..,he⟩
      have h := Finset.mem_range.mp hd
      obtain ⟨x,hx,y,hy,hxy⟩ := hA.2 d (Finset.mem_range.mpr (by omega))
      exact ⟨x,Finset.mem_insert_of_mem hx,y,Finset.mem_insert_of_mem hy,hxy⟩
  rw [← hc]
  exact (short hi).trans (Finset.card_insert_le ..)

/-- Greatest span of a ruler with at most k distinct marks, k positive. -/
noncomputable def capacity (k : ℕ) : ℕ := sSup {N | F N ≤ k}

theorem bounded (k : ℕ) : BddAbove {N | F N ≤ k} := by
  refine ⟨k^2,fun n (h : F n ≤ k) => ?_⟩
  have hs : n ≤ F n ^ 2 := by
    rw [minimum_eq]
    exact SparseRulers.Reference.span_le_F_sq n
  exact hs.trans (Nat.pow_le_pow_left h _)

theorem le_capacity {N k : ℕ} (h : F N ≤ k) : N ≤ capacity k :=
  le_csSup (bounded k) h

/-- Every positive budget is attained and is exhausted at its furthest span. -/
theorem saturation {k : ℕ} (hk : 0 < k) : F (capacity k) = k := by
  have hm : F (capacity k) ≤ k :=
    Nat.sSup_mem (s := {N | F N ≤ k}) ⟨0,show F 0 ≤ k by rw [at_zero]; omega⟩ (bounded k)
  have hn : k < F (capacity k + 1) := by
    by_contra! h
    exact Nat.not_succ_le_self _ (le_capacity h)
  have := step (capacity k)
  omega

theorem capacity_grows : Tendsto capacity atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  apply le_capacity
  apply (short (trivial_ruler_is_perfect n)).trans
  simpa [TrivialRuler] using hk

theorem dual_limit :
    Tendsto (fun k : ℕ => (capacity k : ℝ) / (k:ℝ)^2) atTop
      (𝓝 ((erdos170.answer^2)⁻¹)) := by
  have h := (erdos170.squared_limit.comp capacity_grows).inv₀
    (by linarith [Ruler170.Controls.lower_sq] : erdos170.answer^2 ≠ 0)
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp [saturation hk]


/-- Maximality already forces the exact number of distinct marks. -/
theorem maximal_iff (g : List ℕ) :
    IsMaximal g ↔ IsComplete g ∧ capacity (g.length + 1) = g.sum := by
  constructor
  · intro h
    obtain ⟨a,ha,hs,hl⟩ := optimal_list (capacity (g.length + 1))
    rw [saturation (Nat.succ_pos _)] at hl
    have hu := h.2 a ha (Nat.succ.inj hl)
    rw [hs] at hu
    exact ⟨h.1, le_antisymm hu (le_capacity ((size_bounds h.1).1.trans (size_bounds h.1).2))⟩
  · rintro ⟨hg,he⟩
    refine ⟨hg,fun a ha hl => ?_⟩
    rw [← he, ← hl]
    exact le_capacity ((size_bounds ha).1.trans (size_bounds ha).2)

theorem optimal_iff (g : List ℕ) :
    IsOptimal g ↔ IsComplete g ∧ capacity (g.length + 1) = g.sum := by
  rw [← maximal_iff]
  refine ⟨fun h => h.2, fun h => ⟨(minimal_iff g).mpr ⟨h.1, ?_⟩,h⟩⟩
  rw [← ((maximal_iff g).mp h).2, saturation (Nat.succ_pos _)]

/-- This witness uses exactly k distinct marks, not only k list positions. -/
theorem realize {k : ℕ} (hk : 0 < k) :
    ∃ g : List ℕ, IsOptimal g ∧ g.sum = capacity k ∧
      g.length + 1 = k ∧ (marks g).card = k := by
  obtain ⟨g,hg,hs,hl⟩ := optimal_list (capacity k)
  rw [saturation hk] at hl
  have hb := size_bounds hg
  rw [hs,hl,saturation hk] at hb
  exact ⟨g,(optimal_iff g).mpr ⟨hg,by rw [hl,hs]⟩,hs,hl,le_antisymm hb.2 hb.1⟩

/-- The nonvacuity needed for an eventual statement about optimal lists. -/
theorem cofinal (N : ℕ) :
    ∃ g : List ℕ, IsOptimal g ∧ N < g.sum := by
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and
    (capacity_grows.eventually (eventually_gt_atTop N))).exists
  obtain ⟨g,hg,hs,_⟩ := realize hk
  exact ⟨g,hg,hs.symm ▸ h⟩

theorem family_cost {g : List ℕ} {r s : ℕ}
    (h : g = wichmannGaps r s ∨ g = (wichmannGaps r s).reverse) :
    3 * g.sum + 2 ≤ (g.length + 1)^2 + (g.length + 1) := by
  have hi : 3 * (4 * r * (r + s + 2) + 3 * (s + 1)) + 2 ≤
      (4 * r + s + 2 + 1)^2 + (4 * r + s + 2 + 1) := by
    zify
    nlinarith [sq_nonneg ((2:ℤ)*r - s + 1)]
  rcases h with rfl | rfl <;>
    simpa only [List.sum_reverse, List.length_reverse, wichmannGaps_sum,
      wichmannGaps_length] using hi

/-- In fact the family eventually fails even the weaker minimality test. -/
theorem eventual_exclusion :
    ∀ᶠ n in atTop, ∀ g : List ℕ, g.sum = n → IsMinimal g →
      ¬ ∃ r s : ℕ, g = wichmannGaps r s ∨ g = (wichmannGaps r s).reverse := by
  filter_upwards [erdos170.eventual,eventually_ge_atTop 10] with n hn h10
  intro g hs hg
  rintro ⟨r,s,hw⟩
  have hi := family_cost hw
  rw [((minimal_iff g).mp hg).2,hs] at hi
  have ha : 3 * (n:ℝ) + 2 ≤ (F n : ℝ)^2 + (F n : ℝ) := by exact_mod_cast hi
  have hb : (10:ℝ) ≤ n := by exact_mod_cast h10
  have hc := (div_lt_iff₀ (by linarith : 0 < (n:ℝ))).mp hn
  nlinarith [sq_nonneg ((F n:ℝ) - 5)]

/-- Negation of the exact eventual conjecture, with both optimality predicates. -/
theorem not_wichmann_conjecture : ¬ WichmannStatement := by
  rintro ⟨N,hN⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 eventual_exclusion
  obtain ⟨g,hg,hl⟩ := cofinal (max N n)
  exact hn g.sum (le_of_lt ((le_max_right ..).trans_lt hl)) g rfl hg.1
    (hN g hg ((le_max_left ..).trans_lt hl))

end SparseRuler

#print axioms SparseRuler.dual_limit
#print axioms SparseRuler.optimal_iff
#print axioms SparseRuler.not_wichmann_conjecture
#print SparseRuler.WichmannStatement
