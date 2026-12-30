module

public import Ruler170.StripCalibrate

/-! Tres columnas de coeficientes con error y dos pruebas de precio. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

structure Trio where
  a : List ℤ
  b : List ℤ
  c : List ℤ

namespace Trio
variable (q : Trio)

def valid (p : Panel) (Z : ℕ) := calibrated p Z 0 0 q.a && calibrated p Z 1 1 q.b &&
    calibrated p Z 0 2 q.c

def priced (t g L : ℝ) :=
  g * (realGrid q.a t)^2 ≤ L ∧
  g * ((realGrid q.a t+0.00605*realGrid q.c t)^2+0.0121*t*(realGrid q.b t)^2) ≤ L

theorem down {t f g L : ℝ} (h : q.priced t g L) (u : 0 ≤ t) (v : f ≤ g) :
    q.priced t f L :=
  ⟨(mul_le_mul_of_nonneg_right v (sq_nonneg _)).trans h.1,
    (mul_le_mul_of_nonneg_right v (by positivity)).trans h.2⟩

theorem distance {a A B C P Q R : ℝ} (i : a ∈ Set.Icc (0:ℝ) 0.11)
    (e : |A-P| ≤ 2e-10) (f : |B-Q| ≤ 2e-10) (g : |C-R| ≤ 2e-10) :
    ‖synth a A B C - synth a P Q R‖ ≤ 1e-9 := by
  have E : synth a A B C - synth a P Q R = synth a (A-P) (B-Q) (C-R) := by
    unfold synth
    push_cast
    ring
  have H := pow_le_pow_left₀ i.1 i.2 2
  have S : |A-P+a^2/2*(C-R)| ≤ 3e-10 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^2/2)]
    linarith only [e,mul_le_mul (show a^2/2 ≤ 0.00605 by linarith only [H]) g
      (abs_nonneg _) (by norm_num)]
  rw [E]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [synth_sq]
  have F := pow_le_pow_left₀ (abs_nonneg _) f 2
  have T := pow_le_pow_left₀ (abs_nonneg _) S 2
  rw [sq_abs] at F T
  linarith only [T,mul_le_mul H F (sq_nonneg _) (sq_nonneg _)]

theorem result {p : Panel} (s : p.Sound) (b : p.modulus 0 ≤ 1.1) {Z : ℕ}
    (h : q.valid p Z = true) {D y L : ℝ} (d : 0 < D) (v : D ≤ Z*y)
    (r : y ∈ Set.Icc (0:ℝ) 1) (u : q.priced (y^2) (gate D (Z*y)) L) :
    Approx p D (Z*y) L := by
  simp only [valid,Bool.and_eq_true] at h
  intro a ha
  refine ⟨synth a (realGrid q.a (y^2)) (y*realGrid q.b (y^2)) (realGrid q.c (y^2)),?_,?_⟩
  · rw [model_synth s]
    exact distance ha (by simpa using precision s b (by decide) h.1.1 r)
      (by simpa using precision s b (by decide) h.1.2 r)
      (by simpa using precision s b (by decide) h.2 r)
  apply extremes ha (gate_low d v) u.1
  rw [mul_pow,← mul_assoc (0.0121:ℝ)]
  exact u.2

end Trio

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.Trio.down
#check @Ruler170.FinitePoly.Strip.Trio.distance
#check @Ruler170.FinitePoly.Strip.Trio.result
#print axioms Ruler170.FinitePoly.Strip.Trio.down
#print axioms Ruler170.FinitePoly.Strip.Trio.distance
#print axioms Ruler170.FinitePoly.Strip.Trio.result
