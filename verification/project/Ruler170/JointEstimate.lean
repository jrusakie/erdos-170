module

public import Ruler170.JointForm
public import Ruler170.LowGeometry
public import Ruler170.TraceAxisBudget

/-! Forma completa a partir de una sola norma de proyección y del signo habitual. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)
open Ruler170.Shares

namespace Joint

theorem estimate {B C : Action} {A : Axes} {a d : ℝ} {D : Form} {f : ℝ → ℝ}
    {x y : Cell → ℝ} (u : A.u = Forms.step x) (v : A.v = Forms.step y)
    (q : Frame f) (p : Toeplitz B D) (b : Positive B) (a0 : 0 ≤ a)
    (h : C.Bound 0.00382) (r : d ∈ Icc 0.019 0.0263)
    (m : Gram.Test (Gram.schur
      (combined A B C a (d+Gram.margin+0.002433)).entry D a d)) :
    Gram.margin * Spectral.weight f ≤
      (combined A B C a (d+Gram.margin+0.002433)).form f := by
  let g := omitPart f
  have t : Frame g := omit_frame q
  have e : perpendicular g := omit_perp q.signal
  have H := schur m r (p.nonneg (coeff f)) (nonnegative g)
    (mixed_B p a (coeff f) t.signal e) (crossing (coeff f) t e h)
  have V := mul_nonneg a0 (b g t)
  have E : Gram.norm2 (coeff f) + Spectral.weight g = Spectral.weight f := by
    rw [omit_weight q.signal,Grid.split]
  rw [E] at H
  rw [Action.split _ q,Forms.low,
    expand _ _ _ _ _ (step_frame (coeff f)) t.signal,Action.form,
    expand _ _ _ _ _ t t.signal,killed u v t.signal e,killed u v t.signal e,
    e (coeff f),square]
  unfold Action.form at H V
  linarith only [H,V]

open IntegerAxes

theorem step_axes {x y : ℕ} (p : IntegerAxes.Valid x y) :
    p.axes.u = Forms.step (coordinates x 30) ∧ p.axes.v = Forms.step (coordinates y 29) :=
  by simp [IntegerAxes.Valid.axes]

theorem vertex {Z : Test} {r : ℝ} {f : ℝ → ℝ}
    (m : UpperTest ((plan Z).sign 0.6219 r))
    (h : ((plan Z).kernel 0.6219 r).operator.Bound 0.00382)
    (q : Frame f) :
    Gram.margin * Spectral.weight f ≤ ((plan Z).model.vertex 0.6219 r).form f := by
  have S := (m.sign ((plan Z).sign_symm _ _)).test ((plan Z).sign_symm _ _)
  have G : Gram.Test (Gram.schur ((plan Z).model.vertex 0.6219 r).entry
      Band.D 0.6219 (gap 0.6219)) := by
    rw [← (plan Z).assembled]
    exact S
  have E : diagonalTerm 0.6219 = gap 0.6219 + Gram.margin + 0.002433 := by unfold gap; ring
  change Gram.margin * Spectral.weight f ≤
    (combined chosen kernelB.operator ((plan Z).kernel 0.6219 r).operator 0.6219
      (diagonalTerm 0.6219)).form f
  change Gram.Test (Gram.schur
    (combined chosen kernelB.operator ((plan Z).kernel 0.6219 r).operator 0.6219
      (diagonalTerm 0.6219)).entry Band.D 0.6219 (gap 0.6219)) at G
  rw [E] at G ⊢
  have R := step_axes orthogonal_pair
  exact estimate (A := chosen) R.1 R.2 q
    Band.certified Forms.positive (by norm_num) h gap_box G

theorem signal_bound {Z : Test} {r : ℝ} {c : Recipe} (u : c.Regular) (n : Near c.b)
    (fit : (plan Z).Precision c) (hr : r ∈ Second)
    (m : UpperTest ((plan Z).sign 0.6219 r))
    (h : ((plan Z).kernel 0.6219 r).operator.Bound 0.00382)
    {f : ℝ → ℝ} (s : Signal f) (o : c.supported f) :
    0.00593 * Spectral.weight f ≤ c.value 0.6219 r f := by
  have q := n.frame (c := c) s o
  have H := vertex m h q
  have D := (fit.profiles r hr).spatial_error n u (show (0.6219:ℝ) ∈ First by simp [First])
  apply le_trans _ (replacement u fit.axes D q)
  change 0.00593 * Spectral.weight f ≤
    ((plan Z).model.vertex 0.6219 r).form f - 1e-10 * Spectral.weight f
  unfold Gram.margin at H
  linarith only [H,nonnegative f]

end Joint
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Joint
#check @estimate
#check @vertex
#check @signal_bound
#print axioms estimate
#print axioms vertex
#print axioms signal_bound
