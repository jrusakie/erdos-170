module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # Selecting disjoint witnesses for ordinary differences on a weighted grid -/

namespace SparseRulers.MatchingSample

open Finset
open scoped BigOperators

variable {n : ℕ} {p : ℕ → ℝ}

/-- Independent inclusion with the prescribed, possibly different, probabilities. -/
def weight (n : ℕ) (p : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  (∏ i ∈ A, p i) * ∏ i ∈ range n \ A, (1-p i)

def mean (n : ℕ) (p : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ A ∈ (range n).powerset, weight n p A * f A

def hit (s A : Finset ℕ) : ℝ := if s ⊆ A then 1 else 0

private theorem weight_nonneg (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1)
    {A : Finset ℕ} (hA : A ⊆ range n) : 0 ≤ weight n p A := by
  exact mul_nonneg (prod_nonneg fun i hi ↦ (hp i (mem_range.mp (hA hi))).1)
    (prod_nonneg fun i hi ↦ sub_nonneg.mpr (hp i (mem_range.mp (mem_sdiff.mp hi).1)).2)

private theorem mean_hit (s : Finset ℕ) (hs : s ⊆ range n) :
    mean n p (hit s) = ∏ i ∈ s, p i := by
  let g (i : ℕ) := if i ∈ s then 0 else 1-p i
  have term (A : Finset ℕ) (hA : A ∈ (range n).powerset) : weight n p A * hit s A =
      (∏ i ∈ A, p i) * ∏ i ∈ range n \ A, g i := by
    by_cases h : s ⊆ A
    · simp only [weight, hit, if_pos h, mul_one]
      congr 1
      exact prod_congr rfl fun i hi ↦ (if_neg fun hi' ↦ (mem_sdiff.mp hi).2 (h hi')).symm
    · obtain ⟨i, hi, hnot⟩ := not_subset.mp h
      rw [hit, if_neg h, mul_zero, prod_eq_zero (mem_sdiff.mpr ⟨hs hi, hnot⟩)
        (show g i = 0 from if_pos hi), mul_zero]
  have point (i : ℕ) : p i + g i = if i ∈ s then p i else 1 := by
    by_cases h : i ∈ s <;> simp [g, h]
  rw [mean, sum_congr rfl term, ← prod_add]
  simp_rw [point]
  simp [inter_eq_right.mpr hs]

private theorem mean_one : mean n p (fun _ ↦ 1) = 1 := by
  have h : hit ∅ = fun _ ↦ 1 := by funext A; simp [hit]
  simpa only [h, prod_empty] using mean_hit (p := p) (n := n) ∅ (empty_subset _)

private theorem mean_const (a : ℝ) : mean n p (fun _ ↦ a) = a := by
  have h := mean_one (p := p) (n := n)
  simpa [mean, sum_mul] using congrArg (· * a) h

private theorem mean_sum {I : Type*} (s : Finset I) (f : I → Finset ℕ → ℝ) :
    mean n p (fun A ↦ ∑ i ∈ s, f i A) = ∑ i ∈ s, mean n p (f i) := by
  simp only [mean, Finset.mul_sum]
  exact sum_comm

private theorem mean_add (f g : Finset ℕ → ℝ) :
    mean n p (fun A ↦ f A + g A) = mean n p f + mean n p g := by simp [mean, mul_add, sum_add_distrib]

private theorem mean_sub (f g : Finset ℕ → ℝ) :
    mean n p (fun A ↦ f A - g A) = mean n p f - mean n p g := by simp [mean, mul_sub, sum_sub_distrib]

private theorem mean_scale (a : ℝ) (f : Finset ℕ → ℝ) :
    mean n p (fun A ↦ a * f A) = a * mean n p f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

private theorem mean_le (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1) {f g : Finset ℕ → ℝ}
    (h : ∀ A ⊆ range n, f A ≤ g A) : mean n p f ≤ mean n p g :=
  sum_le_sum fun A hA ↦ mul_le_mul_of_nonneg_left (h A (mem_powerset.mp hA))
    (weight_nonneg hp (mem_powerset.mp hA))

private theorem hit_mul (s t A : Finset ℕ) : hit s A * hit t A = hit (s ∪ t) A := by
  simp only [hit, union_subset_iff]
  split_ifs <;> simp_all

/-- The cost of a possible covariance is bounded by the mean of the first indicator. -/
private theorem variance_hits {I : Type*} (s : Finset I) (sites : I → Finset ℕ)
    (hs : ∀ i ∈ s, sites i ⊆ range n) (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1)
    {D : ℕ} (neighbors : ∀ i ∈ s, (s.filter fun j ↦ ¬ Disjoint (sites i) (sites j)).card ≤ D) :
    let z (A : Finset ℕ) := ∑ i ∈ s, hit (sites i) A
    let m := ∑ i ∈ s, ∏ j ∈ sites i, p j
    mean n p (fun A ↦ (z A - m)^2) ≤ D * m := by
  classical
  intro z m
  let f i := hit (sites i)
  let u i := ∏ j ∈ sites i, p j
  have hu i (hi : i ∈ s) : 0 ≤ u i := prod_nonneg fun j hj ↦ (hp j (mem_range.mp (hs i hi hj))).1
  have single i (hi : i ∈ s) : mean n p (f i) = u i := mean_hit _ (hs i hi)
  have hz : mean n p z = m := (mean_sum s f).trans (sum_congr rfl single)
  have pair i (hi : i ∈ s) j (hj : j ∈ s) :
      mean n p (fun A ↦ f i A * f j A) ≤ u i * u j +
        (if Disjoint (sites i) (sites j) then 0 else u i) := by
    by_cases h : Disjoint (sites i) (sites j)
    · simp only [f, hit_mul, mean_hit _ (union_subset (hs i hi) (hs j hj)), prod_union h,
        if_pos h, add_zero, u, le_refl]
    · rw [if_neg h]
      apply (mean_le hp (g := f i) ?_).trans
      · rw [single i hi]
        linarith only [mul_nonneg (hu i hi) (hu j hj)]
      · intro A _
        dsimp [f, hit]
        split_ifs <;> norm_num
  have hz2 (A : Finset ℕ) : z A ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i A * f j A := by
    simp only [z, f, sq, sum_mul, mul_sum]
    exact sum_comm
  have hvar : mean n p (fun A ↦ z A ^ 2) ≤ m^2 + D*m := by
    simp_rw [hz2, mean_sum]
    have row i (hi : i ∈ s) : (∑ j ∈ s, mean n p (fun A ↦ f i A * f j A)) ≤ u i*m + D*u i := by
      apply (sum_le_sum (pair i hi)).trans
      rw [sum_add_distrib, ← mul_sum]
      apply add_le_add_right
      rw [sum_ite]
      simp only [sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast neighbors i hi) (hu i hi)
    simpa [m, u, sq, sum_add_distrib, ← sum_mul, ← mul_sum] using sum_le_sum row
  have expand (A : Finset ℕ) : (z A-m)^2 = (z A)^2 - (2*m) * z A + m^2 := by ring
  simp_rw [expand, mean_add, mean_sub, mean_scale, mean_const, hz]
  linarith

def pairs (n d : ℕ) (A : Finset ℕ) :=
  (range (n-d)).filter fun i ↦ {i, i+d} ⊆ A

def triples (n d : ℕ) (A : Finset ℕ) :=
  (range (n-2*d)).filter fun i ↦ {i, i+d, i+2*d} ⊆ A

/-- Keep a pair unless its upper endpoint also starts a pair. -/
def starts (n d : ℕ) (A : Finset ℕ) :=
  (pairs n d A).filter fun i ↦ i+d ∉ pairs n d A

private theorem deletion (n d : ℕ) (A : Finset ℕ) :
    (pairs n d A).card ≤ (starts n d A).card + (triples n d A).card := by
  apply (card_le_card (t := starts n d A ∪ triples n d A) ?_).trans (card_union_le ..)
  intro i hi
  by_cases hn : i+d ∈ pairs n d A
  · apply mem_union_right
    simp only [pairs, mem_filter, mem_range, insert_subset_iff, singleton_subset_iff] at hi hn
    simp only [triples, mem_filter, mem_range, insert_subset_iff, singleton_subset_iff]
    exact ⟨by omega, hi.2.1, hi.2.2, (show i+d+d = i+2*d by omega) ▸ hn.2.2⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hi, hn⟩)

private theorem extract {I : Type*} [Fintype I] (n d : ℕ) (A : Finset ℕ)
    (h : Fintype.card I ≤ (starts n d A).card) :
    ∃ ends : Bool × I ↪ A, ∀ i, (ends (true,i)).val = (ends (false,i)).val + d := by
  classical
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (starts n d A) by simpa using h)
  let x (i : I) := (s i).val
  have hpair i : x i ∈ pairs n d A := (mem_filter.mp (s i).property).1
  have hnext i : x i+d ∉ pairs n d A := (mem_filter.mp (s i).property).2
  have hin i : x i ∈ A ∧ x i+d ∈ A := by
    simpa only [insert_subset_iff, singleton_subset_iff] using (mem_filter.mp (hpair i)).2
  have hx : Function.Injective x := fun i j h ↦ s.injective (Subtype.ext h)
  let f : Bool × I → A := fun z ↦ if z.1 then ⟨_, (hin z.2).2⟩ else ⟨_, (hin z.2).1⟩
  refine ⟨⟨f, ?_⟩, fun _ ↦ rfl⟩
  rintro ⟨b,i⟩ ⟨c,j⟩ he
  have hv := congrArg Subtype.val he
  cases b <;> cases c <;> simp [f] at hv ⊢
  · exact hx hv
  · exact (hnext j (hv ▸ hpair i)).elim
  · exact (hnext i (hv.symm ▸ hpair j)).elim
  · exact hx hv

private theorem row_failure (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1) {P δ : ℝ}
    (hP : 0 ≤ P) (hmax : ∀ i < n, p i ≤ P) (hδ : 0 < δ) {d q : ℕ} (hd : 0 < d)
    (hμ : q + δ ≤ ∑ i ∈ range (n-d), p i * p (i+d)) :
    mean n p (fun A ↦ if (starts n d A).card ≤ q then (1:ℝ) else 0) ≤
      12 * (n:ℝ)*P^2 / δ^2 + 2 * (n:ℝ)*P^3 / δ := by
  let s := range (n-d)
  let e (i : ℕ) : Finset ℕ := {i, i+d}
  let μ := ∑ i ∈ s, p i * p (i+d)
  have inside i (hi : i ∈ s) : i+d < n := by have := mem_range.mp hi; omega
  have ends i (hi : i ∈ s) : e i ⊆ range n := by
    have hh := inside i hi
    simp only [e, insert_subset_iff, singleton_subset_iff, mem_range]; omega
  have count A : (∑ i ∈ s, hit (e i) A) = ((pairs n d A).card : ℝ) := sum_boole ..
  have prod2 (i : ℕ) : ∏ j ∈ e i, p j = p i * p (i+d) := by
    rw [show e i = insert i {i+d} from rfl, prod_insert (by simp only [mem_singleton]; omega),
      prod_singleton]
  have neigh i (_ : i ∈ s) : (s.filter (fun j ↦ ¬ Disjoint (e i) (e j))).card ≤ 3 := by
    apply (card_le_card (t := {i,i+d,i-d}) ?_).trans card_le_three
    intro j hj
    obtain ⟨k, hk, hk'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    simp [e] at hk hk' ⊢
    omega
  have var := variance_hits s e ends hp neigh
  dsimp only at var
  simp only [count, prod2] at var
  have mu_bound : μ ≤ n * P^2 := by
    calc
      _ ≤ ∑ _i ∈ s, P^2 := sum_le_sum fun i hi ↦ by
        have h := inside i hi
        rw [sq]
        exact mul_le_mul (hmax i (by omega)) (hmax _ h) (hp _ h).1 hP
      _ ≤ _ := by simp [s]; gcongr; omega
  let tr (i : ℕ) : Finset ℕ := {i, i+d, i+2*d}
  have triple_bound : mean n p (fun A ↦ ((triples n d A).card : ℝ)) ≤ n*P^3 := by
    have cnt (A : Finset ℕ) : ((triples n d A).card : ℝ) = ∑ i ∈ range (n-2*d), hit (tr i) A :=
      (sum_boole ..).symm
    simp_rw [cnt, mean_sum]
    calc
      _ ≤ ∑ _i ∈ range (n-2*d), P^3 := sum_le_sum fun i hi ↦ by
        have hh := mem_range.mp hi
        rw [mean_hit (n := n) (tr i) (by
          simp only [tr, insert_subset_iff, singleton_subset_iff, mem_range]; omega)]
        have ha : i ≠ i+d := by omega
        have hb : i ≠ i+2*d := by omega
        have hc : i+d ≠ i+2*d := by omega
        simp only [tr, mem_insert, mem_singleton, ha, hb, hc, or_self, not_false_eq_true,
          prod_insert, prod_singleton]
        calc
          _ ≤ P*(P*P) := by
            exact mul_le_mul (hmax i (by omega))
              (mul_le_mul (hmax _ (by omega)) (hmax _ (by omega)) (hp _ (by omega)).1 hP)
              (mul_nonneg (hp _ (by omega)).1 (hp _ (by omega)).1) hP
          _ = _ := by ring
      _ ≤ _ := by simp; gcongr; omega
  let z (A : Finset ℕ) : ℝ := (pairs n d A).card
  let c (A : Finset ℕ) : ℝ := (triples n d A).card
  have bound (A : Finset ℕ) : (if (starts n d A).card ≤ q then (1:ℝ) else 0) ≤
      (4 / δ^2)*(z A - μ)^2 + (2 / δ)*c A := by
    have hcz : 0 ≤ c A := Nat.cast_nonneg _
    have hpos : 0 ≤ (4 / δ^2)*(z A - μ)^2 := by positivity
    split_ifs with h
    · have hdel : z A ≤ (q : ℝ) + c A := by
        dsimp only [z, c]; exact_mod_cast (deletion n d A).trans (Nat.add_le_add_right h _)
      change q + δ ≤ μ at hμ
      by_cases ht : δ ≤ 2 * c A
      · have hh := (le_div_iff₀ hδ).mpr (show 1*δ ≤ 2*c A by linarith)
        linarith only [hh, hpos, show 2*c A/δ = (2/δ)*c A by ring]
      · have hh : δ ≤ 2*(μ-z A) := by linarith
        have hh' := (sq_le_sq₀ hδ.le (by linarith : 0 ≤ 2*(μ-z A))).mpr hh
        have hu : (1:ℝ) ≤ 4*(z A - μ)^2/δ^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hh'])
        linarith only [hu, mul_nonneg (by positivity : 0 ≤ 2/δ) hcz,
          show 4*(z A-μ)^2/δ^2 = (4/δ^2)*(z A-μ)^2 by ring]
    · positivity
  have h := mean_le hp fun A _ ↦ bound A
  rw [mean_add, mean_scale, mean_scale] at h
  change mean n p (fun A ↦ (z A-μ)^2) ≤ (3:ℝ)*μ at var
  apply h.trans
  calc
    _ ≤ (4/δ^2)*(3*(n*P^2)) + (2/δ)*(n*P^3) := by gcongr; exact var.trans (by gcongr)
    _ = _ := by ring

/-- One set achieves the combined size and failed-row estimate. The penalty can be chosen
after the mass and the desired loss have been fixed. -/
theorem select_rows (n q : ℕ) [NeZero q] (hn : 0 < n) (D : Finset ℕ) (hD : D ⊆ range n)
    (pos : ∀ d ∈ D, 0 < d) (p : ℕ → ℝ) (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1)
    {P δ scale penalty : ℝ} (hP : 0 ≤ P) (hmax : ∀ i < n, p i ≤ P) (hδ : 0 < δ)
    (hscale : 0 < scale) (hpen : 0 < penalty)
    (hμ : ∀ d ∈ D, q + δ ≤ ∑ i ∈ range (n-d), p i * p (i+d)) :
    ∃ B ⊆ range n, ∃ J ⊆ D,
      (B.card : ℝ)/scale + penalty * ((D.card : ℝ)-J.card)/n ≤
        (∑ i ∈ range n, p i)/scale + penalty*(12*n*P^2/δ^2 + 2*n*P^3/δ) ∧
      ∃ edges : (d : J) → Bool × Option (ZMod q) ↪ B,
        ∀ d i, (edges d (true,i)).val = (edges d (false,i)).val + d.val := by
  classical
  let bad (A : Finset ℕ) := D.filter fun d ↦ (starts n d A).card ≤ q
  let cost (A : Finset ℕ) := (A.card : ℝ)/scale + penalty*(bad A).card/n
  let r := 12*n*P^2/δ^2 + 2*n*P^3/δ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : mean n p (fun A ↦ (A.card : ℝ)) ≤ ∑ i ∈ range n, p i := by
    calc
      _ ≤ mean n p (fun A ↦ ∑ i ∈ range n, hit {i} A) := mean_le hp fun A hA ↦ by
        simp only [hit, singleton_subset_iff, sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hA, le_refl]
      _ = _ := by rw [mean_sum]; exact sum_congr rfl fun i hi ↦ by simp [mean_hit _ (singleton_subset_iff.mpr hi)]
  have hb : mean n p (fun A ↦ ((bad A).card : ℝ)) ≤ D.card*r := by
    have cnt (A : Finset ℕ) : ((bad A).card : ℝ) =
        ∑ d ∈ D, if (starts n d A).card ≤ q then (1:ℝ) else 0 := (sum_boole ..).symm
    simp_rw [cnt, mean_sum]
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := D) fun d hd ↦ row_failure hp hP hmax hδ (pos d hd) (hμ d hd)
  obtain ⟨B, hBin, hmin⟩ := (range n).powerset.exists_min_image cost (powerset_nonempty _)
  have hbest : cost B ≤ mean n p cost := (mean_const (n := n) (p := p) (cost B)).symm.le.trans
    (mean_le hp fun A ha ↦ hmin A (mem_powerset.mpr ha))
  let J := D.filter fun d ↦ q < (starts n d B).card
  have hpart : (bad B).card + J.card = D.card := by
    simpa [bad, J] using D.card_filter_add_card_filter_not (fun d ↦ (starts n d B).card ≤ q)
  refine ⟨B, mem_powerset.mp hBin, J, filter_subset _ _, ?_, ?_⟩
  · have eq (A : Finset ℕ) : cost A = (1/scale)*(A.card : ℝ) + (penalty/n)*(bad A).card := by
      dsimp [cost]; ring
    change (B.card : ℝ)/scale + penalty*((D.card : ℝ)-J.card)/n ≤ _
    have hh : (D.card : ℝ)-J.card = (bad B).card := by
      have hh : ((bad B).card : ℝ) + J.card = D.card := by exact_mod_cast hpart
      linarith only [hh]
    rw [hh]
    apply hbest.trans
    rw [show cost = _ from funext eq, mean_add, mean_scale, mean_scale]
    have hDn : (D.card : ℝ) ≤ n := by exact_mod_cast (card_le_card hD).trans_eq (card_range n)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    calc
      _ ≤ (1/scale)*(∑ i ∈ range n, p i) + (penalty/n)*(n*r) := by
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_right hDn hr)
      _ = _ := by dsimp [r]; field_simp
  · have ex (d : J) := extract (I := Option (ZMod q)) n d.val B
      (show Fintype.card (Option (ZMod q)) ≤ (starts n d.val B).card by
        simpa [ZMod.card] using (mem_filter.mp d.property).2)
    choose e he using ex
    exact ⟨e, he⟩

end SparseRulers.MatchingSample
