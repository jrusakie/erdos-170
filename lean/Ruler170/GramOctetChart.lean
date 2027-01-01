module

public import Ruler170.GramProfileAxes
public import Ruler170.GramProfileLow
public import Ruler170.GramProfileHigh
public import Ruler170.GramLowPilot

/-! Las tablas para la verificación de filas son las mismas que las de las cotas reales. -/

@[expose] public section
open Finset

namespace Ruler170.Gram.Digits.Octets
open Ruler170.Spectral

open Ruler170.Wirtinger.Trace.Tau
noncomputable section

def appendWords (n : ℕ) (f g : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a < n then f a else g a

theorem Part.chain {s n : ℕ} {T : UpperTables} {f g : ℕ → ℕ}
    (a : Part T f 0 s) (b : Part T (appendWords s f g) s n) :
    Part T (appendWords s f g) 0 (s+n) := by
  have E := a.replace (F := appendWords s f g)
    (fun i hi ↦ by rw [appendWords,ite_eq_left (by omega : i < s)])
  exact E.join (by simpa only [zero_add] using b)

namespace Low

def chart : UpperTables := ⟨commonWord,lowLagWord,lowRiseWord,lowFallWord,
  allThetaWord,allEtaWord,XWord,WWord⟩

theorem chart_eq : chart = tableLow.full := by
  rw [← input_eq,chart,commonWord_eq,lowLagWord_eq,lowRiseWord_eq,lowFallWord_eq,
    allThetaWord_eq,allEtaWord_eq,XWord_eq,WWord_eq]
  simp only [input,tableLow,Ruler170.Wirtinger.Trace.Panels.Cubic.fiveLower,
    Ruler170.Wirtinger.Trace.Panels.Cubic.Five.attach]

def prefix1 : ℕ → ℕ := fun _ ↦ g0

theorem pass1 : Part chart prefix1 0 1 := by
  rw [chart_eq,← input_eq]
  exact pilot

end Low

namespace High

def chart : UpperTables := ⟨commonWord,highLagWord,highRiseWord,highFallWord,
  allThetaWord,allEtaWord,XWord,WWord⟩

theorem chart_eq : chart = tableHigh.full := by
  rw [← input_eq,chart,commonWord_eq,highLagWord_eq,highRiseWord_eq,highFallWord_eq,
    allThetaWord_eq,allEtaWord_eq,XWord_eq,WWord_eq]
  simp only [input,tableHigh,Ruler170.Wirtinger.Trace.Panels.Cubic.fiveUpper,
    Ruler170.Wirtinger.Trace.Panels.Cubic.Five.attach]

def prefix0 : ℕ → ℕ := fun _ ↦ 0

theorem pass0 : Part chart prefix0 0 0 := by
  intro c hc h
  omega

end High

end

end Ruler170.Gram.Digits.Octets
open Ruler170.Gram.Digits.Octets
#check @Low.chart_eq
#check @High.chart_eq
#check @Low.pass1
#check @Part.chain
#print axioms Low.chart_eq
#print axioms High.chart_eq
#print axioms Low.pass1
#print axioms Part.chain
