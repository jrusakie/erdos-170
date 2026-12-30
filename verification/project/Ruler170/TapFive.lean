module

public import Ruler170.TapSpread

/-! Transferencia de los cinco certificados de cifras al presupuesto de la forma. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open IntegerAxes Ruler170.Gram.Digits

structure Five where
  lag : ℕ
  rise : ℕ
  fall : ℕ
  theta : ℕ
  eta : ℕ

namespace Five

def attach (p : Five) (tau : SignedWord) : Six :=
  ⟨tau,wide (2^30) 1416 11 p.lag,wide (2^30) 2831 12 p.rise,
    wide (2^30) 2831 12 p.fall,wide (2^27) 1416 11 p.theta,wide (2^30) 1416 11 p.eta⟩

structure Verified (p : Five) (r : ℤ) : Prop where
  sign : Vertex r
  lag : Chunk (2^30) (xiEntry r) 0 1416 p.lag
  rise : Chunk (2^30) (minusEntry r) 0 2831 p.rise
  fall : Chunk (2^30) (plusEntry r) 0 2831 p.fall
  theta : Chunk (2^27) thetaEntry 0 1416 p.theta
  eta : Chunk (2^30) etaEntry 0 1416 p.eta

theorem Verified.valid {p : Five} {r : ℤ} (v : p.Verified r) {tau : SignedWord}
    (a : ∀ i : Cell, budget.tau.At 60 (profileTau 0.6219 i) (tau.entry rowBase i.val)) :
    (p.attach tau).ValidFor chosenTable (r/10000) := by
  have P : 2*2^30 ≤ rowBase := le_trans (by decide) rowBase_floor
  have Q : 2*2^27 ≤ rowBase := le_trans (by decide) rowBase_floor
  have l := v.lag.word (k := 11) (by decide) P (by decide)
  have m := v.rise.word (k := 12) (by decide) P (by decide)
  have n := v.fall.word (k := 12) (by decide) P (by decide)
  have t := v.theta.word (k := 11) (by decide) Q (by decide)
  have e := v.eta.word (k := 11) (by decide) P (by decide)
  refine ⟨a,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨?_,t.bound i.val i.isLt⟩
    rw [attach,t.read i.val i.isLt]
    exact theta_close i
  · intro i
    refine ⟨?_,l.bound i.val i.isLt⟩
    rw [attach,l.read i.val i.isLt]
    exact xi_close v.sign i
  · intro j h
    refine ⟨?_,m.bound j h⟩
    rw [attach,m.read j h]
    exact minus_close v.sign h
  · intro i
    refine ⟨?_,e.bound i.val i.isLt⟩
    rw [attach,e.read i.val i.isLt]
    exact eta_close i
  intro j h
  refine ⟨?_,n.bound j h⟩
  rw [attach,n.read j h]
  exact plus_close v.sign h

end Five

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.Five.Verified.valid
#print axioms Cubic.Five.Verified.valid
