module

public import Ruler170.TauSamples

/-! Los cinco puntos de K y la segunda diferencia exacta de B. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

theorem neighbors (i : ℤ) :
    node i+dx = node (i+1) ∧ node i-dx = node (i-1) ∧
    node i+2*dx = node (i+2) ∧ node i-2*dx = node (i-2) := by
  simp only [node,Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_ofNat,add_mul,sub_mul,one_mul,
    and_self]

def stencil (i : ℤ) :=
  share (times 194 (smallK i) + times 24 (smallK (i+1)+smallK (i-1)) -
    (smallK (i+2)+smallK (i-2))) 240

theorem stencil_ok (i : ℤ) : Enc (stencil i) (Band.five (node i)) := by
  obtain ⟨p,m,q,r⟩ := neighbors i
  have E := ((((smallK_ok i).times 194).add
    (((smallK_ok (i+1)).add (smallK_ok (i-1))).times 24)).sub
      ((smallK_ok (i+2)).add (smallK_ok (i-2)))).divide 240 (by decide)
  simp only [Int.cast_ofNat] at E
  rw [Band.five,p,m,q,r]
  exact E

def grad (i : ℤ) :=
  (mesh*(recipPi*recipPi)) * (times 2 (smallB i)-smallB (i-1)-smallB (i+1))

theorem lag_node (d : Cell) : Band.lag 0 d = node (-(d.val : ℤ)) := by
  simp [Band.lag,node]

theorem stencil_lag (d : Cell) :
    Enc (stencil (-(d.val : ℤ))) (Band.five (Band.lag 0 d)) := by
  rw [lag_node]
  exact stencil_ok _

theorem grad_ok (d : Cell) : Enc (grad (-(d.val:ℤ))) (Band.D 0 d) := by
  let i := -(d.val:ℤ)
  obtain ⟨p,m,_⟩ := neighbors i
  have E := (smallB_ok i).times 2
  rw [Int.cast_ofNat] at E
  have F := mesh_ok.mul (recipPi_ok.mul recipPi_ok)
  rw [← sq,div_pow,one_pow,mul_one_div] at F
  rw [Band.D,lag_node,m,p]
  exact F.mul ((E.sub (smallB_ok (i-1))).sub (smallB_ok (i+1)))

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @stencil_lag
#check @grad_ok
#print axioms stencil_lag
#print axioms grad_ok
