module

public import Ruler170.EncloseCut
public import Ruler170.EncloseInput

/-!
# Three concrete normalized functions and their common test
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

structure Data where
  rows : List Panel
  scale : ℕ

namespace Data
variable (f : Data)

def valid := chain knot f.rows && decide (0 < f.scale)
def denom : ℤ := (D:ℤ)*f.scale
def check (l r : ℕ) (y : Box) (n : ℕ) :=
  f.rows.all (fun u ↦ inspect u l r (scaled u.z) f.denom y n)
noncomputable def val (x : ℝ) := (curve f.rows).val x / f.scale

variable {f} (h : f.valid = true)
include h

theorem ok : chain knot f.rows = true := by
  rw [valid,Bool.and_eq_true] at h
  exact h.1

theorem positive : 0 < (f.scale:ℝ) := by
  rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.cast_pos.mpr h.2

theorem denom_pos : 0 < (f.denom:ℝ) := by
  rw [denom,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  exact mul_pos (by exact_mod_cast (show 0 < D by decide +kernel)) (positive h)

theorem cert {l r : ℕ} {y : Box} {n : ℕ} (a : f.check l r y n = true)
    (x : ℝ) (u : x ∈ Icc b₀ 1) (e : x ∈ Icc (edge l) (edge r)) :
    y.Holds ((million:ℝ)*f.val x) := by
  obtain ⟨p,m,g,F⟩ := Chain.present (ok h) u
  have E := inspect_ok (Chain.inside (ok h) m).2.1 g e (denom_pos h) (List.all_eq_true.mp a p m)
  rw [denom,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at E
  rw [val,F,height,div_div]
  exact E

theorem off (x : ℝ) (e : x ∉ Icc b₀ 1) : f.val x = 0 := by
  rw [val,Chain.packed,Chain.off (ok h) (by rwa [knot_eq]),zero_div]

omit h in
theorem meas (f : Data) : Measurable f.val := by
  have E : Measurable (curve f.rows).val := by
    rw [← Curve.toSpline_val]
    exact Spline.tape _ |>.meas
  exact E.div_const _

end Data

def forward : Data := ⟨input,1⟩
def dual : Data := ⟨dualData,1⟩

def rescale (u : Panel) : Panel :=
  {u with z := if u.z.isEmpty then [-10^165] else u.z.map (fun k ↦ k*A^2)}

def slope : Data := ⟨slopeData.map rescale,A^2⟩

theorem seed_eq : forward.val = seed.val := by
  funext x
  simp only [Data.val,forward,Nat.cast_one,div_one,seed]

theorem forward_ok : forward.valid = true := by decide +kernel
theorem dual_ok : dual.valid = true := by decide +kernel
theorem slope_ok : slope.valid = true := by decide +kernel

end Ruler170.Enclose
#print axioms Ruler170.Enclose.Data.cert
