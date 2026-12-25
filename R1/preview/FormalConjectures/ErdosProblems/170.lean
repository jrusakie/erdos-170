/-
Copyright 2025 The Formal Conjectures Authors.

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
-- Changes for this edition: fill the three holes, add supporting lemmas and imports.
-- Proofs use the verified anonymous transfer theorem and the signed integer formula.
module

public import FormalConjecturesUtil
public import Ruler170.Digits
public import Ruler170.Refine
public import Ruler170.Witness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Erdős Problem 170

*Reference:* [erdosproblems.com/170](https://www.erdosproblems.com/170)
-/

@[expose] public section

open scoped Topology

namespace Erdos170

/-- An $N$-perfect ruler is a finite subset $A \subseteq \mathbb{N}$ (the marks), such that each
positive integer $k \leq N$ can be measured, that is, expressed as a difference $k = a_1 - a_0$
with $a_0, a_1 \in A$. The set $A$ is then also called a difference basis w.r.t. $N$. -/
@[reducible]
def PerfectRuler (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ k ∈ Finset.range (N + 1), ∃ a₀ ∈ A, ∃ a₁ ∈ A, k = a₁ - a₀

/-- We define the set of all $N$-perfect rulers $A$ of length $N$, i.e.
subsets $A \subseteq \{0, \dots, N\}$, s.t. $A$ is $N$-perfect.
This is also called a restricted difference basis w.r.t. $N$. -/
def PerfectRulersLengthN (N : ℕ) :
    Finset (Finset ℕ) := (Finset.range (N + 1)).powerset.filter (PerfectRuler N)

/-- The trivial ruler with all marks $\{0, \dots, N\}$. -/
abbrev TrivialRuler (N : ℕ) : Finset ℕ := Finset.range (N+1)

/-- Sanity Check: the trivial ruler is actually a perfect ruler if $K \geq N$ -/
@[category API, AMS 5]
lemma trivial_ruler_is_perfect (N : ℕ) : TrivialRuler N ∈ PerfectRulersLengthN N := by
    simp only [PerfectRulersLengthN, Finset.mem_filter, Finset.mem_powerset, Finset.range_subset]
    exact ⟨by simp, fun k hk => ⟨0, by simp, k, hk, rfl⟩⟩

/-- We define a function `F N` as the minimum cardinality of an `N`-perfect ruler of length `N`. -/
def F (N : ℕ) : ℕ :=
    Finset.min' (Finset.image Finset.card (PerfectRulersLengthN N))
                (Finset.image_nonempty.mpr ⟨TrivialRuler N, trivial_ruler_is_perfect N⟩)

/-- The upstream question with its answer slot made a parameter. -/
def Target (x : ℝ) : Prop :=
  Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x)

end Erdos170

namespace Erdos170
open SparseRulers

theorem coverage_eq : PerfectRuler = Reference.PerfectRuler := rfl

theorem domain_eq (N : ℕ) : PerfectRulersLengthN N = Reference.rulers N := by
  ext A
  classical
  unfold PerfectRulersLengthN Reference.rulers
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

theorem membership (N : ℕ) (A : Finset ℕ) :
    A ∈ PerfectRulersLengthN N ↔ IsRuler N A ∧ A.Nonempty := by
  rw [domain_eq, Reference.mem_rulers_iff]

private theorem eq_min {S T : Finset ℕ} (h : S = T) (hs : S.Nonempty) (ht : T.Nonempty) :
    S.min' hs = T.min' ht := by
  subst T
  rfl

theorem minimum_eq (N : ℕ) : F N = Reference.F N :=
  eq_min (congrArg (Finset.image Finset.card) (domain_eq N)) _ _

theorem zero_only (A : Finset ℕ) : A ∈ PerfectRulersLengthN 0 ↔ A = {0} := by
  rw [domain_eq, Reference.mem_rulers_zero]

theorem at_zero : F 0 = 1 := by
  unfold F
  rw [Finset.min'_eq_iff]
  constructor
  · exact Finset.mem_image.mpr ⟨{0}, (zero_only _).mpr rfl, Finset.card_singleton _⟩
  · intro n hn
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hn
    simp [(zero_only _).mp hA]

theorem endpoints {N : ℕ} {A : Finset ℕ} (h : A ∈ PerfectRulersLengthN N) :
    0 ∈ A ∧ N ∈ A := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [(zero_only _).mp h]
  have hr := ((membership ..).mp h).1
  obtain ⟨x,hx,hy⟩ := hr.2 N hN le_rfl
  have := hr.1 _ hy
  have hz : x = 0 := by omega
  subst x
  exact ⟨hx,by simpa using hy⟩

theorem target_eq (x : ℝ) :
    Target x ↔ Filter.Tendsto (fun N : ℕ => (Reference.F N : ℝ) / Real.sqrt N)
      Filter.atTop (nhds x) := by
  simp only [Target, minimum_eq]

end Erdos170

namespace Erdos170

noncomputable def erdos170.answer : ℝ := Ruler170.value

/-- The problem is to determine the limit of the sequence $\frac{F(N)}{\sqrt{N}}$ as $N \to \infty$. -/
@[category research open, question value, AMS 5]
lemma erdos170 : Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 erdos170.answer) := by
  apply (target_eq _).mpr
  rw [erdos170.answer, Ruler170.value_eq]
  exact SparseRulers.Reference.tendsto_ruler_minimum

theorem erdos170.effective (n : ℕ) :
    |(Ruler170.numerator n : ℝ) / 2^n - erdos170.answer| < 1 / 2^n :=
  Ruler170.effective n

theorem erdos170.variational :
    erdos170.answer = sInf SparseRulers.Reference.feasibleMasses :=
  Ruler170.value_eq.trans SparseRulers.Reference.rulerConstant_eq_inf

theorem erdos170.rational :
    erdos170.answer = 1 / Real.sqrt (SparseRulers.IntegerSeries.coefficient 2 +
      ∑' j : ℕ, (SparseRulers.IntegerSeries.coefficient (2^(j+2)) -
        SparseRulers.IntegerSeries.coefficient (2^(j+1)))) :=
  tendsto_nhds_unique ((target_eq _).mp erdos170)
    SparseRulers.IntegerSeries.ruler_minimum_series

end Erdos170

open Filter Finset

namespace Ruler170.Example

theorem upper : SparseRulers.Reference.rulerConstant ≤ 10001341 / 6400000 := by
  apply (Refinement.profile_bound vzero (by decide : 0 < 256)
    (by decide : 0 < target) (A := atom) valid).trans
  rw [Refinement.mass, total, target, atom]
  have hs : Real.sqrt ((256:ℝ) * 2560000000000) = 25600000 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  push_cast
  rw [hs]
  norm_num

end Ruler170.Example

namespace Erdos170

theorem erdos170.squared_upper :
    erdos170.answer^2 ≤ 100026821798281 / 40960000000000 := by
  rw [erdos170.answer, Ruler170.value_eq]
  have h := SparseRulers.Reference.one_le_rulerConstant
  exact (pow_le_pow_left₀ (by linarith) Ruler170.Example.upper 2).trans_eq (by norm_num)

theorem erdos170.squared_lt : erdos170.answer^2 < 24421 / 10000 :=
  erdos170.squared_upper.trans_lt (by norm_num)

theorem erdos170.squared_limit :
    Tendsto (fun n => (F n : ℝ)^2 / n) atTop (𝓝 (erdos170.answer^2)) := by
  simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using erdos170.pow 2

theorem erdos170.eventual :
    ∀ᶠ n in atTop, (F n : ℝ)^2 / n < 24421 / 10000 :=
  erdos170.squared_limit.eventually (gt_mem_nhds erdos170.squared_lt)

end Erdos170

namespace Ruler170.Unrestricted
open Erdos170

/-- All positive distances through n, no constraint on the integer marks. -/
def sizes (n : ℕ) : Set ℕ :=
  {s | ∃ A : Finset ℤ, A.card = s ∧
    ∀ d : ℕ, 1 ≤ d → d ≤ n → ∃ x ∈ A, x+(d:ℤ) ∈ A}

noncomputable def D (n : ℕ) : ℕ := sInf (sizes n)

theorem restricted_witness (n : ℕ) : F n ∈ sizes n := by
  obtain ⟨A,hA,hc⟩ := SparseRulers.Reference.minimizer n
  let f : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  refine ⟨A.map f, ?_, ?_⟩
  · rw [Finset.card_map, minimum_eq, hc]
  · intro d hd hn
    obtain ⟨x,hx,hy⟩ := hA.2 d hd hn
    exact ⟨f x, Finset.mem_map.mpr ⟨x,hx,rfl⟩, Finset.mem_map.mpr
      ⟨x+d,hy, (Nat.cast_add x d : ((x+d:ℕ):ℤ) = (x:ℤ)+d)⟩⟩

theorem attained (n : ℕ) : D n ∈ sizes n :=
  Nat.sInf_mem ⟨_,restricted_witness n⟩

theorem dominates (n : ℕ) : D n ≤ F n := Nat.sInf_le (restricted_witness n)

theorem squared_cost_le (n : ℕ) : (D n : ℝ)^2/n ≤ (F n : ℝ)^2/n :=
  div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast dominates n) 2)
    (Nat.cast_nonneg _)

theorem eventual : ∀ᶠ n in atTop, (D n : ℝ)^2/n < 24421 / 10000 :=
  erdos170.eventual.mono fun n h => (squared_cost_le n).trans_lt h

theorem upper_of_limit {x : ℝ} (h : Tendsto (fun n => (D n : ℝ)^2/n) atTop (𝓝 x)) :
    x ≤ 100026821798281 / 40960000000000 :=
  (le_of_tendsto_of_tendsto h erdos170.squared_limit
    (Eventually.of_forall squared_cost_le)).trans erdos170.squared_upper

theorem exclusion : ¬ ∃ x : ℝ, 24421 / 10000 ≤ x ∧
    Tendsto (fun n => (D n : ℝ)^2/n) atTop (𝓝 x) := by
  rintro ⟨x,hx,h⟩
  exact (not_le_of_gt (by norm_num : (100026821798281:ℝ) / 40960000000000 < 24421 / 10000))
    (hx.trans (upper_of_limit h))

end Ruler170.Unrestricted

namespace Ruler170.Leech
open Erdos170

theorem ordered_pairs (n : ℕ) {A : Finset ℕ} (hA : SparseRulers.IsRuler n A) :
    ∃ f : Bool × Fin n ↪ A × A, ∀ b i,
      (f (b,i)).2.val - ((f (b,i)).1.val : ℝ) =
        if b then (i.val:ℝ)+1 else -((i.val:ℝ)+1) := by
  classical
  have hw (i : Fin n) : ∃ x ∈ A, x + (i.val+1) ∈ A :=
    hA.2 (i.val+1) (by omega) i.isLt
  choose x hx hy using hw
  let f : Bool × Fin n → A × A := fun ⟨b,i⟩ =>
    let p : A × A := (⟨x i, hx i⟩, ⟨x i + (i.val+1), hy i⟩)
    if b then p else p.swap
  have hinj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have h₀ := congrArg (fun p : A × A => p.1.val) h
    have h₁ := congrArg (fun p : A × A => p.2.val) h
    cases b <;> cases c <;> simp only [f, Bool.false_eq_true, if_false, if_true,
      Prod.swap_prod_mk] at h₀ h₁
    all_goals first | omega | (have : i = j := Fin.ext (by omega); subst j; rfl)
  refine ⟨⟨f,hinj⟩, ?_⟩
  intro b i
  cases b <;> simp [f]

private theorem all_pairs {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    ∑ p : ι × ι, (1 - Real.cos (g p.2 - g p.1)) ≤ (Fintype.card ι : ℝ)^2 := by
  have he (f : ι → ℝ) : ∑ p : ι × ι, f p.2 * f p.1 = (∑ i, f i)^2 := by
    rw [Fintype.sum_prod_type, sq, mul_sum]
    exact sum_congr rfl fun i _ => (sum_mul univ f (f i)).symm
  simp only [sum_sub_distrib,Real.cos_sub,sum_add_distrib,he (fun i => Real.cos (g i)),
    he (fun i => Real.sin (g i)),sum_const,card_univ,Fintype.card_prod,Nat.cast_mul,
    nsmul_eq_mul,mul_one]
  nlinarith only [sq_nonneg (∑ i, Real.cos (g i)),sq_nonneg (∑ i, Real.sin (g i))]

theorem weighted (n : ℕ) (u : ℝ) :
    2 * ∑ i ∈ range n, (1 - Real.cos (((i:ℝ)+1)*u)) ≤ (F n : ℝ)^2 := by
  classical
  obtain ⟨A,hA,hc⟩ := SparseRulers.Reference.minimizer n
  obtain ⟨f,hf⟩ := ordered_pairs n hA
  let g := fun a : A => (a.val:ℝ)*u
  let w := fun p : A × A => 1 - Real.cos (g p.2 - g p.1)
  have he (b : Bool) (i : Fin n) : w (f (b,i)) = 1 - Real.cos (((i.val:ℝ)+1)*u) := by
    dsimp only [w,g]
    rw [← sub_mul,hf]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, neg_mul, Real.cos_neg]
  rw [minimum_eq,← hc,← Fintype.card_coe]
  apply le_trans _ (all_pairs g)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := univ.map f) (t := univ)
    (subset_univ _) (f := w) fun p _ _ => sub_nonneg.mpr (Real.cos_le_one _))
  rw [sum_map,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => 1 - Real.cos (((i:ℝ)+1)*u)), two_mul]

noncomputable def avg (t : ℝ) (n : ℕ) :=
  (∑ i ∈ range n, Real.cos (((i:ℝ)+1)*(t/n)))/(n:ℝ)

private theorem telescope (h : ℝ) (n : ℕ) :
    2*Real.sin h * (∑ i ∈ range n, Real.cos (((i:ℝ)+1)*(2*h))) =
      Real.sin ((2*(n:ℝ)+1)*h) - Real.sin h := by
  have he (i : ℕ) :
      2*Real.sin h * Real.cos (((i:ℝ)+1)*(2*h)) =
        Real.sin ((2*((i+1:ℕ):ℝ)+1)*h) - Real.sin ((2*(i:ℝ)+1)*h) := by
    push_cast
    rw [show (2*((i:ℝ)+1)+1)*h = ((i:ℝ)+1)*(2*h)+h by ring,
        show (2*(i:ℝ)+1)*h = ((i:ℝ)+1)*(2*h)-h by ring,
        Real.sin_add,Real.sin_sub]
    ring
  rw [mul_sum]
  simp_rw [he]
  simpa only [Nat.cast_zero, mul_zero, zero_add, one_mul] using
    sum_range_sub (fun i : ℕ => Real.sin ((2*(i:ℝ)+1)*h)) n

theorem average_limit {t : ℝ} (ht : t ≠ 0) : Tendsto (avg t) atTop (𝓝 (Real.sin t / t)) := by
  let h (n : ℕ) := (t/2)/(n:ℝ)
  have hh : Tendsto h atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hn := (tendsto_const_nhds (x := t)).add hh
  have hs : Tendsto (fun n => Real.sin (t+h n) - Real.sin (h n)) atTop (𝓝 (Real.sin t)) := by
    simpa [Function.comp_def] using
      ((Real.continuous_sin.tendsto _).comp hn).sub ((Real.continuous_sin.tendsto _).comp hh)
  have hc : Tendsto (fun n => t*Real.sinc (h n)) atTop (𝓝 t) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := t)).mul ((Real.continuous_sinc.tendsto 0).comp hh)
  apply (hs.div hc ht).congr'
  filter_upwards [eventually_gt_atTop 0, hc.eventually_ne ht] with n hn' hd
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hn1 : h n ≠ 0 := div_ne_zero (div_ne_zero ht (by norm_num)) hn0
  have he := telescope (h n) n
  rw [show (2*(n:ℝ)+1)*h n = t+h n by unfold h; field_simp,
    show 2*h n = t/n by unfold h; ring] at he
  change (Real.sin (t+h n) - Real.sin (h n)) / (t*Real.sinc (h n)) = avg t n
  rw [div_eq_iff hd, ← he, avg, Real.sinc_of_ne_zero hn1]
  have hid : t = (2 * h n)*n := by unfold h; field_simp
  have hd' : t * (Real.sin (h n) / h n) = 2 * Real.sin (h n) * n := by
    rw [hid]
    field_simp
  rw [hd',mul_comm (_ / _) _,mul_assoc _ (n:ℝ) (_ / _),mul_div_cancel₀ _ hn0]

theorem cost (t : ℝ) (ht : t ≠ 0) : 2 * (1 - Real.sin t/t) ≤ erdos170.answer^2 := by
  have htend := (tendsto_const_nhds (x := (2:ℝ))).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (average_limit ht))
  apply le_of_tendsto_of_tendsto htend erdos170.squared_limit
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := weighted n (t/n)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  dsimp only [avg]
  nth_rw 1 [← div_self hn'.ne']
  rw [← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hn'.le

end Ruler170.Leech

namespace Erdos170

/-- A known lower bound to the limit by Leech [Le56], which is $1.56\dots$. -/
noncomputable abbrev lower_bound := √(sSup {2 * (1 - Real.sin θ / θ) | θ ≠ 0})
/-- A known upper bound obtained by constructing Wichmann's Rulers [Wi63]. -/
noncomputable abbrev upper_bound := √3

theorem erdos170.in_bounds : erdos170.answer ∈ Set.Icc lower_bound upper_bound := by
  have hpos : 0 ≤ erdos170.answer := by
    rw [erdos170.answer, Ruler170.value_eq]
    exact zero_le_one.trans SparseRulers.Reference.one_le_rulerConstant
  constructor
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨hpos,csSup_le ⟨_,1,by norm_num,rfl⟩ ?_⟩
    rintro y ⟨t,ht,rfl⟩
    exact Ruler170.Leech.cost t ht
  · nth_rw 1 [← Real.sqrt_sq hpos]
    exact Real.sqrt_le_sqrt (erdos170.squared_upper.trans (by norm_num))

/-- The existence of the limit has been proved by Erdős and Gál [ErGa48].
The lower bound has been proven by Leech [Le56], who refined an argument of Rédei and Rényi.
The upper bound is due to Wichmann [Wi63]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000001"]
lemma erdos170.existing_bounds :
  ∃ x ∈ Set.Icc lower_bound upper_bound,
    Filter.Tendsto (fun N => F N / √N) Filter.atTop (𝓝 x) :=
  ⟨erdos170.answer, erdos170.in_bounds, erdos170⟩

end Erdos170

#print axioms Erdos170.erdos170
#print axioms Erdos170.erdos170.answer
#print axioms Erdos170.erdos170.effective
#print axioms Erdos170.minimum_eq
#print axioms Erdos170.erdos170.existing_bounds
#print axioms Erdos170.erdos170.variational
#print axioms Ruler170.Unrestricted.exclusion
