module

public import Ruler170.FormPerturb

/-!
# Matrix entries, the three omitted norms and scalar errors

The derivative matrix is shared by all four vertices. There is
only one compact Fourier operator. The two approximate reference
directions are the same in all four matrices.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

structure Model where
  axes : Axes
  E : Kernel
  C : ℝ → ℝ → Kernel

namespace Model
variable (M : Model)

def vertex (a r : ℝ) :=
  combined M.axes kernelB.operator (M.C a r).operator a (diagonalTerm a)

structure Data {c : Recipe} (u : c.Regular) (P : Grid) : Prop where
  close : Nearby c.axes M.axes
  directions : small M.axes
  pair_error : distance (pairKernel c.b) M.E ≤ (1e-10)^2
  pair_norm : M.E.operator.Bound 0.00043
  pair_entries : P.E = M.E.operator.entry
  toeplitz : Toeplitz kernelB.operator P.D
  four : ∀ a ∈ ({0.6219,0.6303} : Set ℝ), ∀ r ∈ ({-0.0048,0.0071} : Set ℝ),
    scalar P a = diagonalTerm a ∧
    distance (u.spatial a r) (M.C a r) ≤ (5e-11)^2 ∧
    (M.C a r).operator.Bound 0.00243 ∧
    P.M a r = (M.vertex a r).entry

theorem comparison {c : Recipe} {u : c.Regular} {P : Grid} (h : M.Data u P)
    (l : 0.16019716 ≤ c.b) : c.Comparison P := by
  intro f t b
  have q : Frame f := ⟨t,fun x e ↦ b _ (fun j ↦ e (padded l j))⟩
  refine ⟨M.E.operator.upper h.pair_norm h.pair_entries q ?_,fun a ha r hr ↦ ?_⟩
  · have E := (abs_le.mp (perturb q (by norm_num) h.pair_error)).2
    rw [integral_pair q] at E
    linarith only [E]
  obtain ⟨d,e,n,m⟩ := h.four a ha r hr
  have a0 : 0 ≤ a := by
    rcases (show a = 0.6219 ∨ a = 0.6303 from ha) with z|z <;> rw [z] <;> norm_num
  apply lower_estimate h.directions h.toeplitz positive n a0 q
  · rw [d]
    exact m
  rw [d]
  exact replacement u h.close e q

end Model

def ByOperators (q : Point) : Prop :=
  q.p.Even ∧ ResidualTests q.s.b q.s.h q.s.p ∧ cluster q ∧
  ∃ M : Model, M.Data (regular q.s q.w q.axes) q.grid

theorem by_operators {h v p : ℝ → ℝ} (t : Stationary.Arc h v p) (e : Cover ByOperators) :
    Cover Rows := by
  apply by_signal
  apply e.weaken
  rintro q ⟨a,b,c,M,r⟩
  have L := (t.locate q.s.sol).2.2.2.1
  have J : 0.16019716 ≤ (recipe q.s q.w q.axes).b := by
    change 0.16019716 ≤ q.s.b
    have H : 0.16019716 ≤ Stationary.b₀ - 2.36e-39 := by norm_num [Stationary.b₀]
    linarith only [L,H]
  exact ⟨a,b,c,M.comparison r J⟩

end Ruler170.Forms
#print axioms Ruler170.Forms.by_operators
