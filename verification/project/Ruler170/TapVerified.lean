module

public import Ruler170.TapHighX1
public import Ruler170.TapHighX2
public import Ruler170.TapHighX3
public import Ruler170.TapHighX4
public import Ruler170.TapLowX1
public import Ruler170.TapLowX2
public import Ruler170.TapLowX3
public import Ruler170.TapLowX4
public import Ruler170.TapHighZ1
public import Ruler170.TapHighZ2
public import Ruler170.TapHighZ3
public import Ruler170.TapLowZ1
public import Ruler170.TapLowZ2
public import Ruler170.TapLowZ3
public import Ruler170.TapShared
public import Ruler170.TapUpper1024
public import Ruler170.TapPilot

/-! Cinco perfiles completos en los dos vértices sin hipótesis de lectura. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open Ruler170.Gram.Digits

def fall768 : ℕ := 0x8181fb990304b926060af5840c18eff81837e6f0307bd620610fb140c24f558184fe5f030abbce0616f4f40c30e3181867b59030db43e061ce2d40c3cb8c

theorem fall768_ok : Chunk (2^30) (plusEntry (-48)) 768 16 fall768 :=
  checked (by decide +kernel)

def highLag : ℕ :=
  (splice (2*2^30) 960 (splice (2*2^30) 480 hiXi1 hiXi2) (splice (2*2^30) 240 hiXi3 hiXi4))

theorem highLag_ok : Chunk (2^30) (xiEntry 71) 0 1416 highLag :=
  (Chunk.join (n := 960) (m := 456) (s := 0) (by decide) (Chunk.join (n := 480) (m := 480) (s := 0) (by decide) hiXi1_ok hiXi2_ok) (Chunk.join (n := 240) (m := 216) (s := 960) (by decide) hiXi3_ok hiXi4_ok))

def highRise : ℕ :=
  (splice (2*2^30) 1024 (splice (2*2^30) 512 hiMinus1 hiMinus2) (splice (2*2^30) 64 upRise1024 (splice (2*2^30) 90 hiMinus3 (2^30 * ones (2*2^30) 1653))))

theorem highRise_ok : Chunk (2^30) (minusEntry 71) 0 2831 highRise :=
  (Chunk.join (n := 1024) (m := 1807) (s := 0) (by decide) (Chunk.join (n := 512) (m := 512) (s := 0) (by decide) hiMinus1_ok hiMinus2_ok) (Chunk.join (n := 64) (m := 1743) (s := 1024) (by decide) upRise1024_pair.1 (Chunk.join (n := 90) (m := 1653) (s := 1088) (by decide) hiMinus3_ok (minus_tail (r := 71) (Or.inl rfl)))))

def highFall : ℕ :=
  (splice (2*2^30) 1024 (splice (2*2^30) 512 hiPlus1 hiPlus2) (splice (2*2^30) 64 upFall1024 (splice (2*2^30) 90 hiPlus3 (2^30 * ones (2*2^30) 1653))))

theorem highFall_ok : Chunk (2^30) (plusEntry 71) 0 2831 highFall :=
  (Chunk.join (n := 1024) (m := 1807) (s := 0) (by decide) (Chunk.join (n := 512) (m := 512) (s := 0) (by decide) hiPlus1_ok hiPlus2_ok) (Chunk.join (n := 64) (m := 1743) (s := 1024) (by decide) upRise1024_pair.2 (Chunk.join (n := 90) (m := 1653) (s := 1088) (by decide) hiPlus3_ok (plus_tail (r := 71) (Or.inl rfl)))))

def fiveUpper : Five := ⟨highLag,highRise,highFall,allTheta,allEta⟩

theorem fiveUpper_ok : fiveUpper.Verified 71 :=
  ⟨(Or.inl rfl),highLag_ok,highRise_ok,highFall_ok,allTheta_ok,allEta_ok⟩

def lowLag : ℕ :=
  (splice (2*2^30) 960 (splice (2*2^30) 480 loXi1 loXi2) (splice (2*2^30) 240 loXi3 loXi4))

theorem lowLag_ok : Chunk (2^30) (xiEntry (-48)) 0 1416 lowLag :=
  (Chunk.join (n := 960) (m := 456) (s := 0) (by decide) (Chunk.join (n := 480) (m := 480) (s := 0) (by decide) loXi1_ok loXi2_ok) (Chunk.join (n := 240) (m := 216) (s := 960) (by decide) loXi3_ok loXi4_ok))

def lowRise : ℕ :=
  (splice (2*2^30) 768 (splice (2*2^30) 384 loMinus1 loMinus2) (splice (2*2^30) 16 rise768 (splice (2*2^30) 394 loMinus3 (2^30 * ones (2*2^30) 1653))))

theorem lowRise_ok : Chunk (2^30) (minusEntry (-48)) 0 2831 lowRise :=
  (Chunk.join (n := 768) (m := 2063) (s := 0) (by decide) (Chunk.join (n := 384) (m := 384) (s := 0) (by decide) loMinus1_ok loMinus2_ok) (Chunk.join (n := 16) (m := 2047) (s := 768) (by decide) rise768_ok (Chunk.join (n := 394) (m := 1653) (s := 784) (by decide) loMinus3_ok (minus_tail (r := (-48)) (Or.inr rfl)))))

def lowFall : ℕ :=
  (splice (2*2^30) 768 (splice (2*2^30) 384 loPlus1 loPlus2) (splice (2*2^30) 16 fall768 (splice (2*2^30) 394 loPlus3 (2^30 * ones (2*2^30) 1653))))

theorem lowFall_ok : Chunk (2^30) (plusEntry (-48)) 0 2831 lowFall :=
  (Chunk.join (n := 768) (m := 2063) (s := 0) (by decide) (Chunk.join (n := 384) (m := 384) (s := 0) (by decide) loPlus1_ok loPlus2_ok) (Chunk.join (n := 16) (m := 2047) (s := 768) (by decide) fall768_ok (Chunk.join (n := 394) (m := 1653) (s := 784) (by decide) loPlus3_ok (plus_tail (r := (-48)) (Or.inr rfl)))))

def fiveLower : Five := ⟨lowLag,lowRise,lowFall,allTheta,allEta⟩

theorem fiveLower_ok : fiveLower.Verified (-48) :=
  ⟨(Or.inr rfl),lowLag_ok,lowRise_ok,lowFall_ok,allTheta_ok,allEta_ok⟩

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.fiveUpper_ok
#check @Cubic.fiveLower_ok
#print axioms Cubic.fiveUpper_ok
#print axioms Cubic.fiveLower_ok
