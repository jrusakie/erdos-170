module

public import Ruler170.RapidDualSystem
public import Ruler170.RapidReflected
public import Ruler170.RapidSweepError

/-!
# An exact rational procedure for both trial functions

All computational parameters depend on the requested precision alone.
The comparison with the unique solution is a theorem about the output.
-/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Rapid.Construct
open Stationary Exact PolynomialTrial

def loadQ (D : Exact.System) (s : ℚ) (u : Item) (q : Curve) : Curve :=
  Curve.pack (Curve.scale (aRef-u.x) q ++ Moving.action s q D.M ++
    Curve.scale (-1) (symmetric q u.f) ++ [⟨⟨s,true⟩,.scalar 1⟩])

theorem loadQ_val (k : ℕ) {q : Curve} (b : q.Balanced) (p : Piece (right k) q.val) :
    EqOn (loadQ dualSystem (right k) (primal k) q).val (load k q.val) (Icc (right k:ℝ) 1) := by
  intro t ht
  have H : Poly.val (.scalar 1) t = (1:ℝ) :=
    (Poly.scalar_eq t 1).trans Rat.cast_one
  rw [loadQ,Curve.val_pack,Curve.val_add,Curve.val_add,Curve.val_add,
    Curve.val_scale,Curve.val_scale,Moving.action_val (right_axis k),dual_sample,
    symmetric_val b p (primal_residual k).piece,Curve.val_cons,Curve.val_nil]
  simp only [Gate.val,Cut.onR,ite_true,ht.1,H,Rat.cast_sub,cast_a,Rat.cast_neg,
    Rat.cast_one,load,target,adj,modelOp,Cells.model]
  ring

def iterateQ (D : Exact.System) (s : ℚ) (u : Item) : ℕ → Curve
  | 0 => []
  | j+1 => Moving.invert s D (loadQ D s u (iterateQ D s u j))

theorem iterateQ_spec (k j : ℕ) :
    let q := iterateQ dualSystem (right k) (primal k) j
    q.Balanced ∧ q.val = sweeps k j := by
  induction j with
  | zero => exact ⟨fun _ ↦ rfl,rfl⟩
  | succ j ih =>
    obtain ⟨b,v⟩ := ih
    refine ⟨Moving.balanced_invert _ _ _,?_⟩
    have H := sweep_piece k j
    rw [← v] at H
    change (Moving.invert (right k) dualSystem
      (loadQ dualSystem (right k) (primal k) (iterateQ dualSystem (right k) (primal k) j))).val = _
    rw [dual_invert (right_axis k) (loadQ_val k b H),v]
    rfl

structure TrialData where
  s : ℚ
  u : ℚ
  g : Curve
  q : Curve

def trials (n : ℕ) : TrialData :=
  let k := precision n
  let s := right k
  let u := Moving.pair s system Short.seed k
  ⟨s,u.x,u.f,iterateQ dualSystem s u (rounds k)⟩

theorem trials_error {a b : ℝ} {h w : ℝ → ℝ} (S : Solution a b h w) (n : ℕ) :
    let T := trials n
    let δ := (tolerance n:ℝ)/200
    b ≤ T.s ∧ (T.s:ℝ)-b ≤ δ ∧ |(T.u:ℝ)-a| ≤ δ ∧
    (∀ x, |T.g.val x - h x| ≤ δ) ∧
    (∀ x ∈ Icc (T.s:ℝ) 1, |T.q.val x - w x| ≤ δ) := by
  let k := precision n
  have e : (tolerance n:ℝ)/200 = 0.005*(1/2:ℝ)^k := by rw [tol]; unfold k; ring
  have H := primal_error S k
  obtain ⟨l,r,_⟩ := right_bounds S k
  have u : 0 < (1/2:ℝ)^k := by positivity
  have hr : 0.000002*(1/2:ℝ)^k ≤ (tolerance n:ℝ)/200 := by linarith only [e,u]
  have hp : 0.00006*(1/2:ℝ)^k ≤ (tolerance n:ℝ)/200 := by linarith only [e,u]
  dsimp only [trials]
  rw [← primal]
  refine ⟨l,r.trans hr,H.1.trans hp,fun x ↦ (H.2 x).trans hp,?_⟩
  intro x hx
  rw [(iterateQ_spec (precision n) (rounds (precision n))).2,e]
  exact adjoint_error S k x hx

end Ruler170.Rapid.Construct
#check @Ruler170.Rapid.Construct.trials_error
#print axioms Ruler170.Rapid.Construct.trials
#print axioms Ruler170.Rapid.Construct.iterateQ_spec
#print axioms Ruler170.Rapid.Construct.trials_error
