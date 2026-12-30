module

public import Ruler170.ProjectionTest
public import Ruler170.Centre

/-! # The 1,416 orthonormal indicators and the omitted energy -/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral
open Ruler170.Stationary

abbrev Cell := Fin 1416

def dx : ℝ := (1-b₀)/1252
def origin : ℝ := b₀-82*dx
def cell (i : Cell) := Ioo (origin+i.val*dx) (origin+(i.val+1:ℝ)*dx)

theorem dx_pos : 0 < dx := by norm_num [dx,b₀]

theorem width (i : Cell) : volume.real (cell i) = dx := by
  rw [cell,Real.volume_real_Ioo,show origin+(i.val+1:ℝ)*dx-(origin+i.val*dx) = dx by ring,
    max_eq_left dx_pos.le]

theorem ordered {i j : Cell} (h : i < j) : Disjoint (cell i) (cell j) := by
  have v : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  exact disjoint_left.mpr fun _ l r ↦
    (not_lt.mpr (add_le_add_right (mul_le_mul_of_nonneg_right v dx_pos.le) origin)) (r.1.trans l.2)

def coeff (f : ℝ → ℝ) (i : Cell) := (∫ t in cell i, f t) / √dx
def weight (f : ℝ → ℝ) := ∫ t, f t ^ 2
def rest (f : ℝ → ℝ) := weight f - Gram.norm2 (coeff f)

structure Regular (f : ℝ → ℝ) : Prop where
  first : Integrable f
  second : Integrable (fun t ↦ f t ^ 2)

variable {f : ℝ → ℝ}

theorem Regular.abs (h : Regular f) : Regular (fun t ↦ |f t|) :=
  ⟨h.first.abs, by simpa only [sq_abs] using h.second⟩

theorem Regular.unit (h : Regular f) (i : Cell) :
    coeff f i ^ 2 ≤ ∫ t in cell i, f t ^ 2 := by
  let c := (∫ t in cell i, f t)/dx
  have m : volume (cell i) ≠ ⊤ := by
    exact (measure_mono (Ioo_subset_Icc_self (α := ℝ))).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have l : IntegrableOn (fun t ↦ 2*c*f t) (cell i) := h.first.integrableOn.const_mul (2*c)
  have r : IntegrableOn (fun _ ↦ c^2) (cell i) := integrableOn_const m
  have eq : coeff f i ^ 2 = ∫ t in cell i, (2*c*f t - c^2) := by
    rw [integral_sub l r,integral_const_mul,setIntegral_const,width,smul_eq_mul,coeff,
      div_pow,sq_sqrt dx_pos.le]
    have p := dx_pos
    dsimp [c]
    field_simp
    ring
  rw [eq]
  exact integral_mono (l.sub r) h.second.integrableOn
    (fun t ↦ by change 2*c*f t - c^2 ≤ f t^2; linarith only [sq_nonneg (f t - c)])

theorem Regular.bessel (h : Regular f) : 0 ≤ rest f := by
  have d : Pairwise (fun i j ↦ Disjoint (cell i) (cell j)) := by
    intro i j ij
    rcases lt_or_gt_of_ne ij with l|r
    · exact ordered l
    exact (ordered r).symm
  apply sub_nonneg.mpr
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h.unit i)) ?_
  rw [← integral_iUnion_fintype (s := cell) (fun i ↦ measurableSet_Ioo) d
    (fun _ ↦ h.second.integrableOn)]
  exact integral_mono_measure restrict_le_self (ae_of_all _ (fun t ↦ sq_nonneg (f t))) h.second

end Ruler170.Spectral
#print axioms Ruler170.Spectral.Regular.bessel
