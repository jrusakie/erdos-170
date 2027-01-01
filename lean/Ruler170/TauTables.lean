module

public import Ruler170.TapVerified
public import Ruler170.TauPilot
public import Ruler170.TauRange1
public import Ruler170.TauRange2
public import Ruler170.TauRange3
public import Ruler170.TauRange4

/-! Certificados completos de los dos conjuntos de tablas de la forma. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

open Panels.Cubic (Chunk checked splice)
open Panels.Cubic (fiveUpper fiveLower fiveUpper_ok fiveLower_ok wide)
open IntegerAxes

def common : ℕ :=
  (splice (2*2^69) 400 (splice (2*2^69) 32 word0 segment32) (splice (2*2^69) 400 segment400 (splice (2*2^69) 400 segment800 segment1200)))

theorem common_ok : Chunk (2^69) entry 0 1416 common :=
  (Chunk.join (n := 400) (m := 1016) (s := 0) (by decide) (Chunk.join (n := 32) (m := 368) (s := 0) (by decide) word0_ok segment32_ok) (Chunk.join (n := 400) (m := 616) (s := 400) (by decide) segment400_ok (Chunk.join (n := 400) (m := 216) (s := 800) (by decide) segment800_ok segment1200_ok)))

def tableHigh : Six := fiveUpper.attach (wide (2^69) 1416 11 common)
def tableLow : Six := fiveLower.attach (wide (2^69) 1416 11 common)

theorem tableHigh_valid : tableHigh.ValidFor chosenTable 0.0071 := by
  rw [show (0.0071:ℝ) = ((71:ℤ):ℝ)/10000 by norm_num]
  exact fiveUpper_ok.valid (table_ok common_ok)

theorem tableLow_valid : tableLow.ValidFor chosenTable (-0.0048) := by
  rw [show (-0.0048:ℝ) = ((-48:ℤ):ℝ)/10000 by norm_num]
  exact fiveLower_ok.valid (table_ok common_ok)

theorem high_error (i j : Cell) (h : i ≤ j) :
    |2^60*(plan chosenTable).sign 0.6219 0.0071 i j-tableHigh.full.matrix i j| ≤
      ((2827335405 : ℤ) : ℝ) :=
  tableHigh_valid.entry i j h

theorem low_error (i j : Cell) (h : i ≤ j) :
    |2^60*(plan chosenTable).sign 0.6219 (-0.0048) i j-tableLow.full.matrix i j| ≤
      ((2827335405 : ℤ) : ℝ) :=
  tableLow_valid.entry i j h

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @tableHigh_valid
#check @tableLow_valid
#check @high_error
#check @low_error
#print axioms common_ok
#print axioms tableHigh_valid
#print axioms tableLow_valid
#print axioms high_error
#print axioms low_error
