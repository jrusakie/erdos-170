module

public import Ruler170.TraceInside

/-!
# A scalar error budget implies the spatial perturbation estimate
-/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Ruler170.Wirtinger

open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Shares

namespace Trace
open Ruler170.Stationary (b₀)

namespace Errors
variable {A : Plan} {c : Recipe} {a r x y : ℝ} (e : Errors A c r) (t : Near c.b)

theorem majorant_int (x : ℝ) : IntegrableOn (majorant x) mesh := by
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  exact (integrable_const _).add
    (((Pair.flag_int (x+b₀)).add (Pair.flag_int (x-b₀))).const_mul _).integrableOn

theorem majorant_bound (x : ℝ) : (∫ y in mesh, majorant x y) ≤ (5e-11)^2 := by
  have I : IsFiniteMeasure (volume.restrict mesh) := by unfold mesh; infer_instance
  have E := (Pair.flag_int (x+b₀)).add (Pair.flag_int (x-b₀))
  have g : ∀ y, 0 ≤ (Pair.flag (x+b₀) + Pair.flag (x-b₀)) y :=
    fun _ ↦ add_nonneg (Pair.flag_nonneg ..) (Pair.flag_nonneg ..)
  have L := setIntegral_le_integral (s := mesh) E (ae_of_all _ g)
  simp only [Pi.add_apply] at L
  rw [integral_add (Pair.flag_int _) (Pair.flag_int _),Pair.area,Pair.area,Pair.ε] at L
  have H : IntegrableOn (fun y ↦ (1e6)^2 *
      (Pair.flag (x+b₀) y + Pair.flag (x-b₀) y)) mesh := (E.const_mul _).integrableOn
  unfold majorant
  rw [integral_add (integrable_const _) H,setIntegral_const,smul_eq_mul,integral_const_mul]
  linarith only [Pair.length_mesh,L]

include e t

theorem spatial_error (u : c.Regular) (l : a ∈ First) :
    distance (u.spatial a r) (A.kernel a r) ≤ (5e-11)^2 := by
  apply Pair.hs_by_rows _ (sq_nonneg _)
  intro x p
  apply le_trans _ (majorant_bound x)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (majorant_int _)
  filter_upwards [ae_restrict_mem (show MeasurableSet mesh from measurableSet_Icc)] with y q
  simp only [Array2.kernel,Array2.add,Array2.scale,neg_one_mul,← sub_eq_add_neg,
    spatial_eq u a r p q,A.val a r p q]
  exact e.pointwise t p q l

end Errors
end Trace
end Ruler170.Wirtinger
#print axioms Ruler170.Wirtinger.Trace.Errors.spatial_error
