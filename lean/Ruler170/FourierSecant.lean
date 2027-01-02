module

public import Ruler170.LaplaceLeft18

/-! Ampliación de las filas por secantes de la identidad de Fourier. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Secants
open Spline

/-- Componentes en las dos direcciones cartesianas, a escala 10000. -/
structure Sight where
  k : ℕ
  a : ℤ
  b : ℤ
  l : ℤ

structure Rect where
  k : ℕ
  l : ℤ
  r : ℤ
  u : ℤ
  v : ℤ
  deriving DecidableEq

def Sight.line (p : Sight) :=
  planarCode library.read p.k ((den:ℤ)*p.a) ((den:ℤ)*p.b)

def Rect.x (r : Rect) := r.l+r.r
def Rect.y (r : Rect) := r.u+r.v
def Rect.z (r : Rect) := r.l*r.r+r.u*r.v

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

def Sight.Holds (p : Sight) (μ : Measure ℝ) :=
  (p.l:ℝ) < 10000*((p.a:ℝ)*Harmonic.re μ (angle p.k) + p.b*Harmonic.im μ (angle p.k))

def Rect.Holds (r : Rect) (μ : Measure ℝ) :=
  (r.l:ℝ) ≤ 10000*Harmonic.re μ (angle r.k) ∧
  10000*Harmonic.re μ (angle r.k) ≤ r.r ∧
  (r.u:ℝ) ≤ 10000*Harmonic.im μ (angle r.k) ∧
  10000*Harmonic.im μ (angle r.k) ≤ r.v

omit [IsFiniteMeasure μ] in
theorem Rect.issue {r : Rect}
    (l : Sight.Holds ⟨r.k,1,0,r.l⟩ μ) (h : Sight.Holds ⟨r.k,-1,0,-r.r⟩ μ)
    (u : Sight.Holds ⟨r.k,0,1,r.u⟩ μ) (v : Sight.Holds ⟨r.k,0,-1,-r.v⟩ μ) : r.Holds μ := by
  simp only [Sight.Holds,Int.cast_neg,Int.cast_zero,Int.cast_one] at l h u v
  exact ⟨by linarith only [l],by linarith only [h],by linarith only [u],by linarith only [v]⟩

theorem sight_paid (p : Sight) (hk : p.k ≤ 40) :
    Twin μ p.line nilTrack
      ((den:ℝ)*((p.a:ℝ)*Harmonic.re μ (angle p.k) + p.b*Harmonic.im μ (angle p.k))) := by
  apply Twin.on_left (f := vector (angle p.k) (((den:ℤ)*p.a:ℤ):ℝ) (((den:ℤ)*p.b:ℤ):ℝ))
    (planar_under shared hk _ _)
  rw [vector_eval]
  push_cast
  exact le_of_eq (by ring)

theorem Rect.bound (hf : Feasible μ) {r : Rect} (g : r.Holds μ) :
    10000 * (box (angle r.k) + ∫ x, score (angle r.k) x ∂fold μ) ≤
    (r.x:ℝ) * Harmonic.re μ (angle r.k) + r.y * Harmonic.im μ (angle r.k) - r.z/10000 := by
  obtain ⟨l,h,u,v⟩ := g
  rw [← exact_power hf,power,Rect.x,Rect.y,Rect.z]
  push_cast
  linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

end

end Secants
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Secants
#check @Rect.bound
#print axioms Rect.issue
#print axioms sight_paid
#print axioms Rect.bound
