module

public import Ruler170.AffineEnergy

/-!
# A scalar lower test for the remainder of an affine form

The signed measure need not have a density. Any positive
decomposition suffices, without minimisation or Hahn decomposition.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

def Lower (u : Test) (a : ℝ) (m : X) (c : ℝ) :=
  ∃ (P N : Measure ℝ) (_ : IsFiniteMeasure P) (_ : IsFiniteMeasure N),
    m = lift P - lift N ∧ c ≤ -read u m - N.real univ / a

variable (s : Setting)

def clipped (s : Setting) : Test :=
  ⟨Split.density s.μ s.b,(Split.bounded s.small s.b).meas,(Split.bounded s.small s.b).bdd⟩

theorem clip_eq : residual s = clipped s - shape s := rfl

theorem clip_pos (P : Measure ℝ) [IsFiniteMeasure P] : 0 ≤ read (clipped s) (lift P) :=
  integral_nonneg (fun t ↦ (Split.limits s.small s.b t).1)

theorem clip_max (N : Measure ℝ) [IsFiniteMeasure N] :
    read (clipped s) (lift N) ≤ N.real univ / s.A := by
  have E := integral_mono ((good (clipped s)).integrable N)
    (integrable_const (1/s.A)) (fun t ↦ (Split.limits s.small s.b t).2)
  rw [integral_const,smul_eq_mul,mul_one_div] at E
  exact E

theorem minus (u : Test) (x y : X) :
    read u (x-y) = read u x - read u y := rfl

theorem add (u : Test) (x y : X) :
    read u (x+y) = read u x + read u y := rfl

theorem scale (u : Test) (a : ℝ) (x : X) :
    read u (a • x) = a * read u x := rfl

theorem Lower.bound {s : Setting} {m : X} {c : ℝ} (h : Lower (shape s) s.A m c) :
    c ≤ read (residual s) m := by
  obtain ⟨P,N,i,j,rfl,H⟩ := h
  rw [clip_eq,read_sub,minus (clipped _)]
  linarith only [H,clip_pos s P,clip_max s N]

end Ruler170.Affine
#print axioms Ruler170.Affine.Lower.bound
