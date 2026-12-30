module

public import Ruler170.WeightCells

/-!
# Exact integrals at integer lags

The weight of the origin scales as m² and a density scales as m.
Consequently every product in the integer constraint scales as m³.
-/

@[expose] public section
open Real MeasureTheory Set
open Finset (range)
namespace Ruler170.Weights

def total (m A : ℕ) (v : ℕ → ℕ) := A + ∑ i ∈ range m, v i
def pairs (m : ℕ) (v : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range (m-k), v i * v (i+k)
def tally (m A : ℕ) (v : ℕ → ℕ) (j : ℕ) := A * v j + pairs m v (j+1)

def Ordered (m : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ i ∈ range m, ∀ j ∈ range m, i ≤ j → v i ≤ v j

def Valid (m A : ℕ) (v : ℕ → ℕ) : Prop :=
  Ordered m v ∧ ∀ j ∈ range m, m^3 ≤ tally m A v j

instance (m A : ℕ) (v : ℕ → ℕ) : Decidable (Valid m A v) := by
  unfold Valid Ordered
  infer_instance

variable {m : ℕ} (hm : 0 < m)
include hm

theorem integral_height (v : ℕ → ℕ) :
    (∫ x, density m v x) = ((∑ i ∈ range m, v i : ℕ):ℝ)/m^2 := by
  have P := (trial hm v 0).piece
  rw [cells hm P.integrable P.off,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := Finset.mem_range.mp hi
  rw [setIntegral_congr_fun (s:=cell m i) (g:=fun _ ↦ (v i:ℝ)/m)
    measurableSet_Ioc (fun _ hx ↦ density_at hm v h hx),constant hm]
  ring

theorem integral_pair (v : ℕ → ℕ) (k : ℕ) :
    phi (density m v) (edge m k) = (pairs m v k:ℝ)/m^3 := by
  have P := (trial hm v 0).piece
  let f := fun x ↦ density m v x * density m v (x + edge m k)
  have off : ∀ t, t ∉ Icc (0:ℝ) 1 → f t = 0 := by
    intro t ht
    unfold f
    rw [P.off t ht,zero_mul]
  change (∫ x, f x) = _
  rw [cells hm (P.product P.integrable _) off,pairs,Nat.cast_sum,Finset.sum_div]
  have trim : (∑ i ∈ range (m-k), ∫ x in cell m i, f x) =
      ∑ i ∈ range m, ∫ x in cell m i, f x := by
    refine Finset.sum_subset (Finset.range_mono (Nat.sub_le m k)) (fun i _ hik ↦ ?_)
    have bound : m ≤ i+k := by
      rw [Finset.mem_range] at hik
      omega
    have H (x : ℝ) (hx : x ∈ cell m i) : f x = 0 := by
      have u : 1 < x + edge m k :=
        ((last hm).symm.trans_le (edge_le hm bound)).trans_lt (moved hx k).1
      unfold f
      rw [P.off _ (fun z ↦ u.not_ge z.2),mul_zero]
    rw [setIntegral_congr_fun (s:=cell m i) (g:=fun _ ↦ (0:ℝ)) measurableSet_Ioc H]
    simp
  rw [← trim]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have H (x : ℝ) (hx : x ∈ cell m i) : f x = (v i:ℝ)/m * ((v (i+k):ℝ)/m) := by
    unfold f
    rw [density_at hm v (by omega : i < m) hx,
      density_at hm v (by omega : i+k < m) (moved hx k)]
  rw [setIntegral_congr_fun (s:=cell m i) measurableSet_Ioc H,constant hm,Nat.cast_mul]
  ring

theorem tally_eq (A : ℕ) (v : ℕ → ℕ) (j : ℕ) :
    (tally m A v j:ℝ)/m^3 =
      (A:ℝ)/m^2*((v j:ℝ)/m) + phi (density m v) (edge m (j+1)) := by
  rw [tally,Nat.cast_add,Nat.cast_mul,integral_pair hm]
  ring

theorem measure_mass (A : ℕ) (v : ℕ → ℕ) :
    (Profile.measure ((A:ℝ)/m^2) (density m v)).real (Icc 0 1) = (total m A v:ℝ)/m^2 := by
  rw [(trial hm v A).mass,integral_height hm,total,Nat.cast_add,add_div]

end Ruler170.Weights
#print axioms Ruler170.Weights.measure_mass
#print axioms Ruler170.Weights.tally_eq
