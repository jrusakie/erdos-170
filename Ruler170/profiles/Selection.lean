module

public import MatchingSample
import all MatchingSample

/-!
# Simultaneous control of sampling errors

A weighted second moment augments the anonymous matching argument.
This selection is allowed to depend on a finite family of test functions.
-/
@[expose] public section
open Finset
namespace SparseRulers.MatchingSample

variable {n : ℕ} {p : ℕ → ℝ}

def diff (n : ℕ) (p f : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ i ∈ range n, f i*(hit {i} A - p i)

theorem diff_eq {A : Finset ℕ} (hA : A ⊆ range n) (p f : ℕ → ℝ) :
    diff n p f A = (∑ i ∈ A, f i) - ∑ i ∈ range n, f i*p i := by
  simp only [diff,mul_sub,sum_sub_distrib]
  congr 1
  simp only [hit,singleton_subset_iff,mul_ite,mul_one,mul_zero,
    ← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hA]

theorem test_variance (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1) (f : ℕ → ℝ)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i ≤ 1) :
    mean n p (fun A ↦ (diff n p f A)^2) ≤ ∑ i ∈ range n, p i := by
  let z i (A : Finset ℕ) := f i*(hit {i} A - p i)
  have pair i (hi : i ∈ range n) j (hj : j ∈ range n) :
      mean n p (fun A ↦ z i A*z j A) ≤ (if i=j then p i else 0) := by
    have single (a) (ha : a ∈ range n) : mean n p (hit {a}) = p a := by
      simpa using mean_hit (p:=p) {a} (singleton_subset_iff.mpr ha)
    have expand (A : Finset ℕ) : z i A * z j A =
        (f i*f j)*(hit ({i} ∪ {j}) A - p j*hit {i} A - p i*hit {j} A + p i*p j) := by
      dsimp only [z]
      rw [← hit_mul]
      ring
    simp_rw [expand,mean_scale,mean_add,mean_sub,mean_scale,
      mean_const,single i hi,single j hj]
    by_cases h : i=j
    · subst j
      simp only [union_idempotent,single i hi,ite_true]
      have hfi := hf i (mem_range.mp hi)
      have hpi := hp i (mem_range.mp hi)
      have hh := mul_le_mul hfi.2 hfi.2 hfi.1 zero_le_one
      nlinarith only [mul_le_mul_of_nonneg_right hh hpi.1,
        mul_nonneg (mul_self_nonneg (f i)) (mul_self_nonneg (p i))]
    · have hdis : Disjoint ({i} : Finset ℕ) {j} := by simpa using h
      rw [ite_eq_right h,mean_hit _ (union_subset (singleton_subset_iff.mpr hi)
        (singleton_subset_iff.mpr hj)),prod_union hdis,prod_singleton,prod_singleton]
      exact le_of_eq (by ring)
  have expand A : (diff n p f A)^2 =
      ∑ i ∈ range n, ∑ j ∈ range n, z i A*z j A := by
    simp only [diff,z,sq,sum_mul,mul_sum]
    exact sum_comm
  simp_rw [expand,mean_sum]
  apply sum_le_sum
  intro i hi
  apply (sum_le_sum (pair i hi)).trans
  simp [hi]

/-- Selection criterion suitable for simultaneous weak convergence. -/
theorem weighted_sample {ι : Type} (T : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ a ∈ T, ∀ i < n, 0 ≤ f a i ∧ f a i ≤ 1)
    {q : ℕ} [NeZero q] (hn : 0 < n) (D : Finset ℕ) (hD : D ⊆ range n)
    (pos : ∀ d ∈ D, 0 < d) (hp : ∀ i < n, 0 ≤ p i ∧ p i ≤ 1)
    {P δ S σ : ℝ} (hP : 0 ≤ P) (hmax : ∀ i < n, p i ≤ P) (hδ : 0 < δ)
    (hσ : 0 < σ)
    (hμ : ∀ d ∈ D, q + δ ≤ ∑ i ∈ range (n-d), p i * p (i+d))
    (small : 12*n*P^2/δ^2 + 2*n*P^3/δ + T.card*((∑ i ∈ range n, p i)/S^2) ≤ σ^2) :
    ∃ B ⊆ range n, ∃ J ⊆ D,
      ((D.card:ℝ)-J.card)/n ≤ σ^2 ∧
      (∀ a ∈ T, |(∑ i ∈ B, f a i)/S - (∑ i ∈ range n, f a i*p i)/S| ≤ σ) ∧
      ∃ edges : (d : J) → Bool × Option (ZMod q) ↪ B,
        ∀ d i, (edges d (true,i)).val = (edges d (false,i)).val + d.val := by
  classical
  let bad (A : Finset ℕ) := D.filter fun d ↦ (starts n d A).card ≤ q
  let r := 12*n*P^2/δ^2 + 2*n*P^3/δ
  let term (a : ι) (A : Finset ℕ) := (diff n p (f a) A / S)^2
  let cost (A : Finset ℕ) := (1/(n:ℝ))*(bad A).card+ ∑ a ∈ T, term a A
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : mean n p (fun A ↦ ((bad A).card : ℝ)) ≤ D.card*r := by
    have cnt (A : Finset ℕ) : ((bad A).card : ℝ) =
        ∑ d ∈ D, if (starts n d A).card ≤ q then (1:ℝ) else 0 := (sum_boole ..).symm
    simp_rw [cnt, mean_sum]
    simpa only [sum_const, nsmul_eq_mul] using
      sum_le_sum (s := D) fun d hd ↦ row_failure hp hP hmax hδ (pos d hd) (hμ d hd)
  have he : mean n p cost ≤ σ^2 := by
    dsimp only [cost]
    rw [mean_add,mean_scale,mean_sum]
    apply le_trans _ small
    apply add_le_add
    · have hDn : (D.card:ℝ) ≤ n := by exact_mod_cast (card_le_card hD).trans_eq (card_range n)
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have hh := hb.trans (mul_le_mul_of_nonneg_right hDn hr)
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/(n:ℝ))).trans_eq
        (show (1/(n:ℝ))*(n*r)=r by field_simp)
    · rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro a ha
      have eq : term a = fun A ↦ (1/S^2)*(diff n p (f a) A)^2 := by
        funext A
        dsimp only [term]
        ring
      rw [eq,mean_scale,mul_comm,← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right (test_variance hp _ (hf a ha)) (sq_nonneg _)
  obtain ⟨B,hBin,hmin⟩ := (range n).powerset.exists_min_image cost (powerset_nonempty _)
  have hB := mem_powerset.mp hBin
  have hbest : cost B ≤ σ^2 :=
    ((mean_const (n:=n) (p:=p) (cost B)).symm.le.trans
      (mean_le hp fun A ha ↦ hmin A (mem_powerset.mpr ha))).trans he
  let J := D.filter fun d ↦ q < (starts n d B).card
  have hpart : (bad B).card + J.card = D.card := by
    simpa [bad, J] using D.card_filter_add_card_filter_not (fun d ↦ (starts n d B).card ≤ q)
  have hpos : 0 ≤ (1/(n:ℝ))*(bad B).card := by positivity
  have hterm a : 0 ≤ term a B := sq_nonneg _
  dsimp only [cost] at hbest
  refine ⟨B,hB,J,filter_subset _ _,?_,?_,?_⟩
  · have hh : ((bad B).card : ℝ) + J.card = D.card := by exact_mod_cast hpart
    rw [←hh,add_sub_cancel_right,div_eq_mul_one_div,mul_comm]
    exact (le_add_of_nonneg_right (sum_nonneg fun a _ ↦ hterm a)).trans hbest
  · intro a ha
    have bound : term a B ≤ σ^2 :=
      (single_le_sum (f:=fun a ↦ term a B) (fun a _ ↦ hterm a) ha).trans
        ((le_add_of_nonneg_left hpos).trans hbest)
    apply (sq_le_sq₀ (abs_nonneg _) hσ.le).mp
    rw [sq_abs,← sub_div]
    simpa only [term,diff_eq hB] using bound
  · have ex (d : J) := extract (I := Option (ZMod q)) n d.val B
      (show Fintype.card (Option (ZMod q)) ≤ (starts n d.val B).card by
        simpa [ZMod.card] using (mem_filter.mp d.property).2)
    choose e he using ex
    exact ⟨e,he⟩

end SparseRulers.MatchingSample
#print axioms SparseRulers.MatchingSample.weighted_sample
