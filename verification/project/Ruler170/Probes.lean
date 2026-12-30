module

public import Ruler170.Atoms
public import Ruler170.LocalRows

/-! # The finite tests read by the output of the localization procedure -/

@[expose] public section
open MeasureTheory Measure Filter Set
open scoped Classical
noncomputable section

namespace Ruler170.Branches
open Ruler170.Borel Windows Reduction Ruler170.Localization

def window (s : Set ℝ) (m : MeasurableSet s) : Test :=
  ⟨s.indicator (fun _ ↦ 1),⟨measurable_const.indicator m,1,fun x ↦ by
    by_cases h : x ∈ s <;> simp [h]⟩⟩

def closed (a b : ℝ) := window (Icc a b) measurableSet_Icc
def left (t : ℝ) := window (Ico 0 t) measurableSet_Ico
def right (t : ℝ) := window (Ioc (1-t) 1) measurableSet_Ioc

def first : Test :=
  ⟨(Ico (0:ℝ) (1/20)).indicator id,⟨measurable_id.indicator measurableSet_Ico,1,fun x ↦ by
    by_cases h : x ∈ Ico (0:ℝ) (1/20)
    · rw [indicator_of_mem h,id,abs_of_nonneg h.1]
      linarith [h.2]
    rw [indicator_of_notMem h,abs_zero]
    exact zero_le_one⟩⟩

def square (t : ℝ) : Test :=
  ⟨(Ico (0:ℝ) (1/20)).indicator (fun x ↦ (x-t)^2),⟨by
    exact Measurable.indicator (by fun_prop) measurableSet_Ico, (1+|t|)^2,fun x ↦ by
    by_cases h : x ∈ Ico (0:ℝ) (1/20)
    · rw [indicator_of_mem h,abs_of_nonneg (sq_nonneg _),← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_of_nonneg h.1]
      linarith [h.2]
    rw [indicator_of_notMem h,abs_zero]
    exact sq_nonneg _⟩⟩

def EquivOn (F : Finset Test) (μ ν : Measure ℝ) :=
  ∀ f ∈ F, (∫ x, f.val x ∂μ) = ∫ x, f.val x ∂ν

def Coordinates (μ ν : Measure ℝ) :=
  Rows μ (ν.real (Icc 0.16 1)) (ν.real (Icc 0.20 1)) (ν.real (Icc 0.40 1))

variable {μ ν : Measure ℝ} {F G : Finset Test}

theorem EquivOn.mono (h : EquivOn F μ ν) (l : G ⊆ F) : EquivOn G μ ν :=
  fun _ e ↦ h _ (l e)

theorem EquivOn.mass (h : EquivOn F μ ν) {s : Set ℝ} {m : MeasurableSet s}
    (l : window s m ∈ F) : μ.real s = ν.real s := by
  have E := h _ l
  simpa only [window,integral_indicator m,setIntegral_const,smul_eq_mul,mul_one] using E

def fixed : Finset (ℝ × ℝ) :=
  {(0.015,0.16),(0.02,0.16),(0.025,0.16),(0.03,0.16),(0.035,0.16),(0.04,0.16),
   (0.05,0.16),(0.05,0.18),(0.05,0.20),(0.06,0.16),(0.08,0.16),(0.10,0.16),
   (0.12,0.16),(0.14,0.16),(0,0.16),(0,0.18),(0,0.20),(0,0.22),
   (0.16,1),(0.20,1),(0.40,1)}

def readout : Finset Test :=
  {first,left (1/20),left 0.1,right 0.1} ∪
  fixed.image (fun z ↦ closed z.1 z.2) ∪
  (boxes.map (fun L ↦ square L.pos)).toFinset

theorem window_eq (h : EquivOn readout μ ν) (z : ℝ × ℝ) (p : z ∈ fixed) :
    μ.real (Icc z.1 z.2) = ν.real (Icc z.1 z.2) :=
  h.mass (m := measurableSet_Icc) (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨z,p,rfl⟩)))))

theorem cluster_eq (h : EquivOn readout μ ν) : initial μ = initial ν :=
  h.mass (m := measurableSet_Ico) (show left (1/20) ∈ readout from
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (by simp)))))

theorem first_eq (h : EquivOn readout μ ν) :
    (∫ x, x ∂front μ) = ∫ x, x ∂front ν := by
  have E := h first (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (by simp)))))
  simpa only [first,integral_indicator measurableSet_Ico,front,id] using E

theorem second_eq (h : EquivOn readout μ ν) (L : Leaf) (p : L ∈ boxes) :
    second μ L.pos = second ν L.pos := by
  have E := h (square L.pos) (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨L,p,rfl⟩))))
  simpa only [square,integral_indicator measurableSet_Ico,front,second] using E

theorem ends_eq (h : EquivOn readout μ ν) :
    μ.real (Ico 0 0.1) = ν.real (Ico 0 0.1) ∧ μ.real (Ioc (1-0.1) 1) = ν.real (Ioc (1-0.1) 1) :=
  ⟨h.mass (m := measurableSet_Ico) (show left 0.1 ∈ readout from
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (by simp))))),
    h.mass (m := measurableSet_Ioc) (show right 0.1 ∈ readout from
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (by simp)))))⟩

end Ruler170.Branches
#print axioms Ruler170.Branches.second_eq
