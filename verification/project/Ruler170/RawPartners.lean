module

public import Ruler170.RawSlice

/-! Lectura de los productos con los ejes sin sustituir el valor medio por el valor central. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Finset

def sumZ (f : ℕ → ℤ) (n : ℕ) : ℤ := Nat.rec 0 (fun i z ↦ z + f i) n

theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sum_range_succ,← ih]; rfl

def oct (f : ℕ → ℤ) (n : ℕ) := sumZ (fun i ↦ sumZ (fun k ↦ f (8*i+k)) 8) n

theorem oct_eq (f : ℕ → ℤ) (n : ℕ) : oct f n = ∑ i ∈ range (8*n), f i := by
  simp only [oct,sumZ_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

def Slice.partner (a : Slice) (word : ℕ) : ℤ :=
  oct (fun i ↦ (↑(component word i)-2^26)*a.band i) 177

theorem Slice.partner_eq {a : Slice} (h : a.Valid) (w r : ℕ) :
    dot a.val (√dx • Forms.step (coordinates w r)) =
      (a.partner w : ℝ) / (unitN * (denom:ℝ) * 2^r) := by
  have P := sqrt_pos_of_pos dx_pos
  have Q : 0 < (denom:ℝ) := by norm_num [denom]
  have R := unit_pos
  rw [dot_mul,Forms.against_step _ a.regular,Finset.mul_sum,partner,oct_eq,
    ← Fin.sum_univ_eq_sum_range
      (fun i ↦ ((component w i:ℤ)-2^26)*a.band i) 1416,Int.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Spectral.coeff,band_eq h,coordinates,IntegerAxes.signed,Int.cast_mul]
  field_simp

theorem disjoint_pair {f g : ℝ → ℝ} (p : Signal f) (q : Signal g)
    (h : ∀ x, f x = 0 ∨ g x = 0) :
    Spectral.weight (f+g) = Spectral.weight f + Spectral.weight g := by
  have H (x : ℝ) : (f+g) x ^2 = (f x)^2+(g x)^2 := by
    rcases h x with e|e <;> simp [e]
  simp only [Spectral.weight,H,integral_add p.regular.second q.regular.second]

theorem Slice.separate (a b : Slice) (e : a.r ≤ b.l) (x : ℝ) :
    a.val x = 0 ∨ b.val x = 0 := by
  by_cases h : x ∈ Ioo (atN a.l) (atN a.r)
  · have H : atN a.r ≤ atN b.l := div_le_div_of_nonneg_right (by exact_mod_cast e) mesh_pos.le
    exact .inr (indicator_of_notMem (show x ∉ Ioo (atN b.l) (atN b.r) from fun v ↦ (h.2.trans_le H).not_ge v.1.le) _)
  exact .inl (indicator_of_notMem h _)

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Slice.partner_eq
#check @RawPrice.disjoint_pair
#check @RawPrice.Slice.separate
#print axioms RawPrice.Slice.partner_eq
#print axioms RawPrice.disjoint_pair
#print axioms RawPrice.Slice.separate
