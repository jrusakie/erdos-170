module

public import Ruler170.WirtingerCell
public import Ruler170.FormCertificate

/-!
# Assembly of the cell inequalities on the padded mesh
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Spectral

def edge (i : ℕ) := origin + i*dx

theorem length (i : ℕ) : edge (i+1)-edge i = dx := by
  unfold edge
  push_cast
  ring

theorem strict (i : ℕ) : edge i < edge (i+1) :=
  sub_pos.mp (by rw [length]; exact dx_pos)

theorem inside_mesh {i : ℕ} (a : i < 1416) : Icc (edge i) (edge (i+1)) ⊆ mesh := by
  have E : (((i+1:ℕ):ℝ)) ≤ 1416 := by exact_mod_cast a
  exact Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (by positivity) dx_pos.le))
    (add_le_add_right (mul_le_mul_of_nonneg_right E dx_pos.le) _)

variable {f g : ℝ → ℝ}

theorem cell_int (a : IntegrableOn f mesh) {i : ℕ} (h : i < 1416) :
    IntervalIntegrable f volume (edge i) (edge (i+1)) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (strict i).le).mpr (a.mono_set (inside_mesh h))

def localInt (f : ℝ → ℝ) (i : ℕ) := ∫ x in edge i..edge (i+1), f x

theorem join (a : IntegrableOn f mesh) :
    ∑ i : Cell, localInt f i = ∫ x in mesh, f x := by
  rw [Fin.sum_univ_eq_sum_range (localInt f)]
  refine (intervalIntegral.sum_integral_adjacent_intervals (a := edge)
    (fun _ h ↦ cell_int a h)).trans ?_
  have h : edge 0 ≤ edge 1416 := by
    simp only [edge,Nat.cast_zero,zero_mul,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) dx_pos.le)
  rw [intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  norm_num only [edge,mesh,Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero]

theorem coeff_eq (f : ℝ → ℝ) (i : Cell) :
    coeff f i = localInt f i / √dx := by
  rw [coeff,localInt,intervalIntegral.integral_of_le (strict _).le,integral_Ioc_eq_integral_Ioo]
  simp only [cell,edge,Nat.cast_add,Nat.cast_one]

structure Derivative (f g : ℝ → ℝ) : Prop where
  first : IntegrableOn g mesh
  second : IntegrableOn (fun x ↦ g x ^ 2) mesh
  change : ∀ x ∈ mesh, ∀ y ∈ mesh, f y - f x = prim x g y

theorem Derivative.one (e : Derivative f g) (i : Cell) :
    localInt (fun x ↦ f x^2) i - coeff f i ^ 2 ≤
      (dx/π)^2 * localInt (fun x ↦ g x^2) i := by
  have H := inside_mesh i.isLt
  have A : Changes (edge i) (edge (i.val+1)) f g :=
    fun x hx ↦ e.change _ (H (left_mem_Icc.mpr (strict _).le)) x (H hx)
  have L := deviations (strict _) A (cell_int e.first i.isLt) (cell_int e.second i.isLt)
  rw [length] at L
  rw [coeff_eq]
  exact L

theorem Derivative.bound (e : Derivative f g) (a : Frame f) :
    rest f ≤ (dx/π)^2 * ∫ t in mesh, g t ^ 2 := by
  have E := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ e.one i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,join a.signal.regular.second.integrableOn,
    join e.second,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx ↦ by rw [a.off x hx]; norm_num)] at E
  exact E

end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Derivative.bound
