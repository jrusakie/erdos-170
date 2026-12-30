module

public import Ruler170.CutProbe

/-!
# Exact integrals and bounds for the integral of an absolute value

The power formula works for coefficients in an auxiliary indeterminate.
For integrals there are no point-value tests. The interval calculation
uses equality on the open cells and a separate support argument.
-/

@[expose] public section
open Polynomial MeasureTheory Set Filter
noncomputable section

namespace Ruler170.PolynomialTrial

theorem primitive_eval {R : Type} [CommSemiring R] (p : R[X]) (k : R →+* ℝ)
    (a b : ℝ) :
    (∫ x in a..b, p.eval₂ k x) =
      ∑ i ∈ p.support, k (p.coeff i) * ((b^(i+1)-a^(i+1))/((i : ℝ)+1)) := by
  simp only [eval₂_eq_sum,Polynomial.sum]
  have h : ∀ i ∈ p.support, IntervalIntegrable (fun x : ℝ ↦ k (p.coeff i) * x^i)
      volume a b := fun i _ ↦
    (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum h]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [intervalIntegral.integral_const_mul,integral_pow]

def area (p : ℚ[X]) (a b : ℚ) : ℚ :=
  ∑ i ∈ p.support, p.coeff i * ((b^(i+1)-a^(i+1))/((i : ℚ)+1))

theorem area_cast (p : ℚ[X]) (a b : ℚ) :
    (∫ x in (a : ℝ)..(b : ℝ), ev x p) = (area p a b : ℝ) := by
  change (∫ x in (a : ℝ)..(b : ℝ), p.eval₂ (algebraMap ℚ ℝ) x) = _
  rw [primitive_eval]
  unfold area
  push_cast
  rfl

def total (A : ℚ → ℚ → ℚ) (b : ℚ) : ℚ → List ℚ → ℚ
  | a, [] => A a b
  | a, x :: xs => A a x + total A b x xs

namespace Tape

def Regular (f : Tape) (a b : ℚ) : Prop := a ≤ b ∧ f.Clear a b

def charge (f : Tape) (a b : ℚ) := area (f.cell a b) a b

def cost (f : Tape) (a b : ℚ) : ℚ :=
  (|mid (f.cell a b) a b| + rad (f.cell a b) a b) * (b-a)

def Integral (f : Tape) (a b v : ℚ) : Prop :=
  ∃ xs, chain f.Regular b a xs ∧ total f.charge b a xs = v

def Budget (f : Tape) (a b v : ℚ) : Prop :=
  ∃ xs, chain f.Regular b a xs ∧ total f.cost b a xs ≤ v

variable {f : Tape} {a b v : ℚ} {xs : List ℚ}

theorem Regular.order (h : f.Regular a b) : (a : ℝ) ≤ b := by exact_mod_cast h.1

theorem Regular.int (h : f.Regular a b) : IntervalIntegrable f.run volume a b := by
  refine ((cont (f.cell a b)).intervalIntegrable _ _).congr_uIoo ?_
  rw [uIoo_of_le h.order]
  exact fun _ ht ↦ (stable h.2 ht).symm

theorem Regular.exact (h : f.Regular a b) :
    (∫ t in (a : ℝ)..(b : ℝ), f.run t) = (f.charge a b : ℝ) := by
  rw [charge,← area_cast]
  exact intervalIntegral.integral_congr_Ioo_of_le h.order fun _ ht ↦ stable h.2 ht

theorem Regular.bound (h : f.Regular a b) :
    (∫ t in (a : ℝ)..(b : ℝ), |f.run t|) ≤ (f.cost a b : ℝ) := by
  let c := mid (f.cell a b) a b
  let d := rad (f.cell a b) a b
  have H : ∀ᵐ t : ℝ, t ∈ uIoc (a : ℝ) b → ‖|f.run t|‖ ≤ |(c : ℝ)| + d := by
    rw [uIoc_of_le h.order]
    filter_upwards [volume.ae_ne (b : ℝ)] with t ht hu
    have hu' : t ∈ Ioo (a : ℝ) b := ⟨hu.1,lt_of_le_of_ne hu.2 ht⟩
    rw [Real.norm_eq_abs,abs_abs,stable h.2 hu']
    calc
      |ev t (f.cell a b)| = |(c : ℝ) + (ev t (f.cell a b) - c)| := by
        rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right (open_range _ hu') _)
  have B := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (f := fun t ↦ |f.run t|) H
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.order)] at B
  unfold cost
  push_cast
  exact (le_abs_self _).trans B

theorem regular_chain (h : chain f.Regular b a xs) :
    (a : ℝ) ≤ b ∧ IntervalIntegrable f.run volume a b ∧
    (∫ t in (a : ℝ)..(b : ℝ), f.run t) = (total f.charge b a xs : ℝ) ∧
    (∫ t in (a : ℝ)..(b : ℝ), |f.run t|) ≤ (total f.cost b a xs : ℝ) := by
  induction xs generalizing a with
  | nil =>
    change f.Regular a b at h
    exact ⟨h.order,h.int,h.exact,h.bound⟩
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := chain_iff.mp h
    obtain ⟨hx,hi,he,hb⟩ := ih h₂
    refine ⟨h₁.order.trans hx,h₁.int.trans hi,?_,?_⟩
    · rw [← intervalIntegral.integral_add_adjacent_intervals h₁.int hi,h₁.exact,he,
        total,Rat.cast_add]
    · have hA : IntervalIntegrable (fun t ↦ |f.run t|) volume a x := by
        simpa only [Real.norm_eq_abs] using h₁.int.norm
      have hB : IntervalIntegrable (fun t ↦ |f.run t|) volume x b := by
        simpa only [Real.norm_eq_abs] using hi.norm
      rw [← intervalIntegral.integral_add_adjacent_intervals hA hB,total,Rat.cast_add]
      exact add_le_add h₁.bound hb

theorem support_eq {g : ℝ → ℝ} (hab : (a : ℝ) ≤ b)
    (h : ∀ t, t ∉ Icc (a : ℝ) b → g t = 0) :
    (∫ t, g t) = ∫ t in (a : ℝ)..(b : ℝ), g t := by
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

theorem Integral.sound (h : f.Integral a b v)
    (off : ∀ t, t ∉ Icc (a : ℝ) b → f.run t = 0) : (∫ t, f.run t) = (v : ℝ) := by
  obtain ⟨xs,hx,rfl⟩ := h
  obtain ⟨le,_,E,_⟩ := regular_chain hx
  exact (support_eq le off).trans E

theorem Budget.sound (h : f.Budget a b v)
    (off : ∀ t, t ∉ Icc (a : ℝ) b → f.run t = 0) : (∫ t, |f.run t|) ≤ (v : ℝ) := by
  obtain ⟨xs,hx,he⟩ := h
  obtain ⟨le,_,_,B⟩ := regular_chain hx
  rw [support_eq le (g := fun t ↦ |f.run t|) fun t ht ↦ by rw [off t ht,abs_zero]]
  exact B.trans (by exact_mod_cast he)

end Tape
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Tape.Integral.sound
#print axioms Ruler170.PolynomialTrial.Tape.Budget.sound
