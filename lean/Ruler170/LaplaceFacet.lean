module

public import Ruler170.LaplaceLink

/-! Proyecciones de P y certificados de semiplano. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

open Ruler170.Borel Ruler170.Branches.Trees.Turn Spline

/-- La normal y el nivel están en las mismas unidades. -/
structure Facet where
  j : Site
  dir : Gaussian
  level : ℤ
  deriving DecidableEq

def Facet.side (f : Facet) : Support :=
  ⟨f.j,f.dir,0,2*f.level,Spline.price (f.dir.x,f.dir.y)⟩

def Facet.line (f : Facet) : Track :=
  dampCode f.j.pole.loc f.j.pole.data.lx f.j.pole.data.ly
    (10^8*f.dir.x) (10^8*f.dir.y)

noncomputable section

def Facet.Holds (f : Facet) (μ : Measure ℝ) :=
  (f.level:ℝ) < plane f.dir.x f.dir.y (P μ f.j.pole.s)

variable {μ : Measure ℝ} {f : Facet}

theorem Facet.Holds.side_ok (h : f.Holds μ) (e : 0 ≤ f.level) : f.side.Holds μ := by
  have n : (0:ℝ) ≤ Spline.price (f.dir.x,f.dir.y) := by
    exact_mod_cast (upper_pos (f.dir.x,f.dir.y) 4).le
  have a : ‖f.dir.val‖ ≤ (Spline.price (f.dir.x,f.dir.y):ℝ) := by
    apply le_of_sq_le_sq _ n
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa only [_root_.sq,Gaussian.val_x,Gaussian.val_y] using sq_le (f.dir.x,f.dir.y)
  simp only [Support.Holds,Facet.side,Int.cast_mul,Int.cast_ofNat,Int.cast_zero]
  exact half n a (by exact_mod_cast e) (le_of_lt h)

variable [IsFiniteMeasure μ]

theorem Facet.testimony (hf : Feasible μ) (f : Facet) :
    Twin μ f.line nilTrack
      (10^8 * plane f.dir.x f.dir.y (P μ f.j.pole.s)) := by
  have s := f.j.sound
  apply Twin.on_left (f := view ((10^8*f.dir.x:ℤ):ℝ) ((10^8*f.dir.y:ℤ):ℝ) f.j.pole.s continuous_id)
    (direct_under s.allowed s.trace_ok _ _)
  rw [view_P (mem_ae_iff.mpr hf.1)]
  push_cast
  unfold plane
  exact le_of_eq (by ring)
end

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @Facet.Holds.side_ok
#print axioms Facet.testimony
#print axioms Facet.Holds.side_ok
