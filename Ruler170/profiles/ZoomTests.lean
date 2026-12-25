module

public import Profiles.Zoom
public import Profiles.Empirical

/-! # The uniform displacement estimate for every length -/
@[expose] public section
open Finset Filter MeasureTheory
open scoped Topology
namespace SparseRulers.Profiles

noncomputable def avg (f : Test) (μ : FiniteMeasure ℝ) : ℝ :=
  ∫ x, f.fn x ∂(μ : Measure ℝ)
noncomputable abbrev wt (μ : FiniteMeasure ℝ) : ℝ := (μ.mass:ℝ)

theorem one_avg (μ : FiniteMeasure ℝ) : avg one μ = wt μ := by
  simp only [avg,one,integral_const,smul_eq_mul,mul_one,wt,FiniteMeasure.mass,
    FiniteMeasure.coeFn_def,Measure.real,ENNReal.coe_toNNReal_eq_toReal]

theorem flip_avg (f : Test) (μ : FiniteMeasure ℝ) :
    avg f.flip μ = wt μ - avg f μ := by
  rw [←one_avg]
  exact integral_sub (one.integrable _) (f.integrable _)

theorem digit_close {i s u b N : ℕ} (hs : 0 < s) (hn : 0 < N) (hi : i ≤ s)
    (hu : u < b) (hfit : (s+1)*b ≤ N) (hupper : N ≤ (s+3)*b) :
    |(i:ℝ)/s - ((i*b+u:ℕ):ℝ)/N| ≤ 3/s := by
  have fit : ((s:ℝ)+1)*b ≤ N := by exact_mod_cast hfit
  have high : (N:ℝ) ≤ ((s:ℝ)+3)*b := by exact_mod_cast hupper
  have low : (i:ℝ)*b ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right b (Nat.le_succ_of_le hi)).trans hfit
  have small : (u:ℝ)*s ≤ N := by
    rw [mul_comm]
    exact_mod_cast (Nat.mul_le_mul (Nat.le_succ s) hu.le).trans hfit
  have sn : (0:ℝ) < s := by positivity
  have nn : (0:ℝ) < N := by positivity
  rw [abs_le]
  push_cast
  constructor <;> field_simp
  · nlinarith only [small,mul_le_mul_of_nonneg_left fit (Nat.cast_nonneg (α:=ℝ) i),
      nn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) b)]
  · nlinarith only [low,mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α:=ℝ) i),
      mul_nonneg sn.le (Nat.cast_nonneg (α:=ℝ) u)]

theorem moved_sum {s b N : ℕ} (hs : 0 < s) (hn : 0 < N) [NeZero b]
    {A B : Finset ℕ} (hA : IsRuler s A) (hB : IsRuler N B)
    (hfit : (s+1)*b ≤ N) (hupper : N ≤ (s+3)*b)
    (P : CyclicBasis b) (hb : ∀ i ∈ A, ∀ x ∈ P.points, i*b+x.val ∈ B)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 3/(s:ℝ) < η) {f : Test} (hf : Stable f σ η) :
    (∑ i ∈ A, grid s f i) * P.points.card ≤ ∑ j ∈ B, (grid N f j + σ) := by
  let digit (t : ℕ × ZMod b) := t.1*b+t.2.val
  have incl : (A ×ˢ P.points).image digit ⊆ B := by
    intro x hx
    obtain ⟨⟨i,u⟩,ht,rfl⟩ := mem_image.mp hx
    exact hb i (mem_product.mp ht).1 u (mem_product.mp ht).2
  have hi : Function.Injective digit := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨hx,hy⟩ := Cylinder.same_anchor u.val_lt v.val_lt (show i*b+u.val=j*b+v.val from e)
    exact Prod.ext hx (ZMod.val_injective b hy)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg incl
    (f:=fun j ↦ grid N f j + σ) (fun j _ _ ↦ add_nonneg (f.bounds _).1 hσ.le))
  rw [sum_image hi.injOn,sum_product,sum_mul]
  refine sum_le_sum fun i hi' ↦ ?_
  rw [mul_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun u hu ↦ ?_
  apply hf
  · exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hA.1 _ hi')⟩
  · exact ⟨by positivity,(div_le_one (by positivity)).mpr
      (by exact_mod_cast hB.1 _ (hb _ hi' _ hu))⟩
  · exact (digit_close hs hn (hA.1 _ hi') u.val_lt hfit hupper).trans_lt hη

noncomputable def keep (s : ℕ) := Real.sqrt ((s:ℝ)/((s:ℝ)+3))

theorem moved {s N : ℕ} (hs : 0 < s) (hn : 0 < N)
    {A B : Finset ℕ} (hA : IsRuler s A) (h : Zoom s N A B)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 3/(s:ℝ) < η) {f : Test} (hf : Stable f σ η) :
    keep s * avg f (empirical s A) ≤ avg f (empirical N B) + σ * wt (empirical N B) := by
  obtain ⟨hB,_,b,hb,hfit,hu,P,hh⟩ := h
  have : NeZero b := ⟨hb.ne'⟩
  have sum := moved_sum hs hn hA hB hfit hu P hh hσ hη hf
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (B.card:ℝ)] at sum
  have nonneg : 0 ≤ ∑ i ∈ A, grid s f i := sum_nonneg fun _ _ ↦ (f.bounds _).1
  have mul := (mul_le_mul_of_nonneg_left P.lower nonneg).trans sum
  have huR : (N:ℝ) ≤ ((s:ℝ)+3)*b := by exact_mod_cast hu
  have low := Real.sqrt_le_sqrt huR
  rw [Real.sqrt_mul (by positivity)] at low
  have hsR : (0:ℝ) < s := by positivity
  have hnR : (0:ℝ) < N := by positivity
  unfold avg wt
  rw [empirical_apply,empirical_apply,empirical_mass,←mul_div_assoc σ,←add_div,keep,
    Real.sqrt_div hsR.le]
  have hdiv : ∀ x : ℝ, Real.sqrt s / Real.sqrt ((s:ℝ)+3) * (x / Real.sqrt s) =
      x / Real.sqrt ((s:ℝ)+3) := by intro x; field_simp
  rw [hdiv,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left low nonneg).trans (by
    rw [mul_comm (Real.sqrt ((s:ℝ)+3)) (Real.sqrt b),←mul_assoc]
    exact mul_le_mul_of_nonneg_right mul (by positivity))

end SparseRulers.Profiles
#print axioms SparseRulers.Profiles.moved
