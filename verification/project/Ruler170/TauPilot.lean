module

public import Ruler170.TauChecked

/-! Primer tramo de τ, con la muestra central y los dos retardos de resonancia cercana. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

open Panels.Cubic (Chunk checked splice)

def word0 : ℕ := 0x7fffff3a5a09a3988200000bb56b720ae2180000740aefb38439a000030d92aaf72d07800011ce181fb14daa0000601780a76806080001ed93aafa28186000099061d2a7bc1480002e35ee736bcf1a0000daadada05b05e80003f94dedbf362960001238ca961d7af480005285541052339a000171a2cb010d7dd8000667921143b39860001c284df93da8b980007aca8e81bf5b920002137800745fb9380008ec3f559bcfc7a00026192c3813b49c8000a1a89dd5839ae20002a9e27bf5309e98000b2be5d511c27660002e992533ac0be18000c1575e4948594a00031e11d4453e3588000ccdb7755a97cd20003453880d891b1e8000d4d07a9779bc7a00035d642f99cca988000d8e0f618b17ba6000a569b983d1467a

theorem word0_ok : Chunk (2^69) entry 0 32 word0 :=
  checked (by decide +kernel)

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @word0_ok
#print axioms word0_ok
