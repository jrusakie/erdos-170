module

public import Short170.Limit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
open Short170 AutocorrRulers.CarryFolding
open Filter Finset
open scoped Topology

namespace Ruler170.Leech
open Erdos170

theorem ordered_pairs (n : ℕ) {A : Finset ℕ} (hA : IsCompleteRestrictedRuler n A) :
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
    cases b <;> cases c <;> simp only [f, Bool.false_eq_true, ite_false, ite_true,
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
  obtain ⟨A,hA,hc⟩ := minimizer n
  obtain ⟨f,hf⟩ := ordered_pairs n hA
  let g := fun a : A => (a.val:ℝ)*u
  let w := fun p : A × A => 1 - Real.cos (g p.2 - g p.1)
  have he (b : Bool) (i : Fin n) : w (f (b,i)) = 1 - Real.cos (((i.val:ℝ)+1)*u) := by
    dsimp only [w,g]
    rw [← sub_mul,hf]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_mul, Real.cos_neg]
  rw [← hc,← Fintype.card_coe]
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

theorem cost (t : ℝ) (ht : t ≠ 0) : 2 * (1 - Real.sin t/t) ≤ C^2 := by
  have htend := (tendsto_const_nhds (x := (2:ℝ))).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub (average_limit ht))
  apply le_of_tendsto_of_tendsto htend squared_limit
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := weighted n (t/n)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  dsimp only [avg]
  nth_rw 1 [← div_self hn'.ne']
  rw [← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hn'.le

private theorem double {x a : ℝ} (h : Real.cos x ≤ a) (l : 0 < Real.cos x) :
    Real.cos (2*x) ≤ 2*a^2-1 := by
  rw [Real.cos_two_mul]
  linarith only [pow_le_pow_left₀ l.le h 2]

private theorem positive {x : ℝ} (h : |x| ≤ 1) : 0 < Real.cos x := by
  have hh := abs_le.mp h
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private theorem sine : Real.sin (9/2) < -(9756/10000) := by
  have h1 : Real.cos (3/16) ≤ 98249/100000 := by
    have h := le_of_abs_le (Real.cos_bound (x := 3/16) (by norm_num))
    norm_num at h
    linarith
  have h2 : Real.cos (3/8) ≤ 93058/100000 := by
    have h := double h1 (positive (by norm_num))
    rw [show (2:ℝ)*(3/16)=3/8 by norm_num] at h
    linarith
  have h3 : Real.cos (3/4) ≤ 73197/100000 := by
    have h := double h2 (positive (by norm_num))
    rw [show (2:ℝ)*(3/8)=3/4 by norm_num] at h
    linarith
  have h4 : Real.cos (3/2) ≤ 725/10000 := by
    have h := double h3 (positive (by norm_num))
    rw [show (2:ℝ)*(3/4)=3/2 by norm_num] at h
    linarith
  have h5 : 0 ≤ Real.cos (3/2) := by
    rw [show (3:ℝ)/2=2*(3/4) by norm_num,Real.cos_two_mul]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := 3/4)]
  have hs : 0 < Real.sin (3/2) := by
    rw [show (3:ℝ)/2=2*(3/4) by norm_num,Real.sin_two_mul]
    have h := Real.sin_gt_sub_cube (x := 3/4) (by norm_num)
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (positive (by norm_num))
  have hs' : 9973/10000 ≤ Real.sin (3/2) := by
    nlinarith [Real.sin_sq_add_cos_sq (3/2), pow_le_pow_left₀ h5 h4 2]
  rw [show (9:ℝ)/2=3*(3/2) by norm_num,Real.sin_three_mul]
  have hsq := pow_le_pow_left₀ (by norm_num) hs' 2
  nlinarith only [hs',mul_le_mul_of_nonneg_right hsq hs.le]

theorem lower : 39/25 < C := by
  have h := cost (9/2) (by norm_num)
  nlinarith only [sine,h,nonnegative]

end Ruler170.Leech
