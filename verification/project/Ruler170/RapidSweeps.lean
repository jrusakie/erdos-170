module

public import Ruler170.RapidLostStrip

/-!
# Linear sweeps at fixed primary data

At each step the same rational cell matrix is inverted. For the proof,
compare against the restriction of the true multiplier. The error of that
restriction in the new equation is paid once per step, with geometric decay.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Rapid.Construct
open Stationary Exact Enclose

def target (k : ℕ) : Action := adj (primal k).x (primal k).f.val
def modelOp (k : ℕ) : Action :=
  (Mesh.grid (right_axis k)).model a₀ (Mesh.mat .dual Short.seed.val)
def load (k : ℕ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - (target k q x - modelOp k q x)
def advance (k : ℕ) (q : ℝ → ℝ) : ℝ → ℝ :=
  (Mesh.grid (right_axis k)).invert a₀ (Mesh.mat .dual Short.seed.val) (load k q)

def sweeps (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => 0
  | j+1 => advance k (sweeps k j)

theorem regular_target (k : ℕ) : Regular (right k) (target k) :=
  Mesh.regular .dual (a := (primal k).x) (primal_residual k).piece

theorem regular_model (k : ℕ) : Regular (right k) (modelOp k) :=
  (Mesh.grid (right_axis k)).regular (a := a₀) _

theorem advance_spec (k : ℕ) {q : ℝ → ℝ} (p : Piece (right k) q) :
    Piece (right k) (advance k q) ∧
    ∀ x ∈ Icc (right k:ℝ) 1, modelOp k (advance k q) x = load k q x := by
  obtain ⟨r,z,b,_⟩ := p.supremum
  have B : ∀ t ∈ Icc (right k:ℝ) 1, |load k q t| ≤ 1 + 0.0201*r := by
    intro t ht
    exact (abs_sub _ _).trans (add_le_add (by norm_num) (dual_near k q p r z b t ht))
  have M : Measurable (load k q) :=
    measurable_const.sub (((regular_target k).meas q p).sub ((regular_model k).meas q p))
  obtain ⟨P,H,_⟩ := (Mesh.grid (right_axis k)).invert_spec
    verified_residuals.narrow.mesh.dual M (by positivity) B
  exact ⟨P,H⟩

theorem sweep_piece (k j : ℕ) : Piece (right k) (sweeps k j) := by
  induction j with
  | zero => exact ⟨measurable_const,⟨0,fun _ ↦ le_of_eq (abs_zero)⟩,fun _ _ ↦ rfl⟩
  | succ j ih => exact (advance_spec k ih).1

theorem advance_error (k : ℕ) {q v : ℝ → ℝ} {e r : ℝ}
    (pq : Piece (right k) q) (pv : Piece (right k) v)
    (he : 0 ≤ e) (hr : 0 ≤ r)
    (b : ∀ x, |q x - v x| ≤ r)
    (d : ∀ x ∈ Icc (right k:ℝ) 1, |target k v x - 1| ≤ e) (t : ℝ) :
    |advance k q t - v t| ≤ 4.22*(0.0201*r+e) := by
  obtain ⟨p,h⟩ := advance_spec k pq
  have R : Resolvent (right k) (modelOp k) 4.22 :=
    (Mesh.grid (right_axis k)).resolvent verified_residuals.narrow.mesh.dual
  refine R.norm _ (p.sub pv) _ (by positivity) ?_ t
  intro x hx
  have c : |target k (q-v) x - modelOp k (q-v) x| ≤ 0.0201*r :=
    dual_near k _ (pq.sub pv) r hr b x hx
  rw [(regular_target k).sub _ _ pq pv x hx,(regular_model k).sub _ _ pq pv x hx] at c
  rw [(regular_model k).sub _ _ p pv x hx,h x hx,load,abs_le]
  constructor <;> linarith only [abs_le.mp c,abs_le.mp (d x hx)]

end Ruler170.Rapid.Construct
#print axioms Ruler170.Rapid.Construct.advance_error
