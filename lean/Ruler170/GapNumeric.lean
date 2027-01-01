module

public import Ruler170.JetFinish
public import Ruler170.JetTrack
public import Ruler170.JetYPos
public import Ruler170.JetYNeg
public import Ruler170.JetHPos
public import Ruler170.JetHNeg
public import Ruler170.JetVPos
public import Ruler170.JetVNeg
public import Ruler170.JetPPos
public import Ruler170.JetPNeg

/-! Constructor aritmético aislado de los módulos de comparación.
    GapNumericEq demuestra su identidad definicional con el constructor analítico. -/

@[expose] public section
noncomputable section
namespace Ruler170.GapNumeric
open Enclose Exact.Short Jets

def jump : Train := [(0,[1])]

def timesInt (k : ℤ) (u : Track) : Track where
  seq := Jets.scale k u.seq
  bits := u.bits.map fun z ↦ (z.1,k*z.2)
  cost := |k| *u.cost
  same := by
    rw [← u.same]
    simp [Jets.scale,tape,letter,Function.comp_def,pack_mul]
  norm := by
    have H (v : Train) : Jets.weight (Jets.scale k v) = |k| *Jets.weight v := by
      induction v with
      | nil => simp [Jets.weight,Jets.scale]
      | cons p v ih =>
        change Jets.weight ((p.1,Enclose.mul k p.2)::Jets.scale k v) = _
        rw [weight_cons,weight_cons,ih,mul_add,sumAbs_mul]
    rw [H]
    exact mul_le_mul_of_nonneg_left u.norm (abs_nonneg _)

def leading (f : Train) :=
  ((Track.start f).times (Track.start jump)).right (B-knot)

def beginZ (n : ℤ) := 161928485356*10^7 + 5895824831444*n

def antiT (u v : Train) :=
  ((Track.start u).times (Track.start v)).times (Track.start jump)

def rampT := Track.start [(B,[0,Jets.S*Jets.S])]

def tipZ (n : ℤ) := 1595912488647*10^7 - 2546936671418*n

def invZ (n : ℤ) := 1595912488647*n

def compactCombo (r s : ℤ) (U V P Q : Train) : Track :=
  let mixT := fun u v ↦ ((Track.start u).times (Track.start v)).collect
  (((timesInt (10^40) (mixT U P)).plus (timesInt (s*10^33) (mixT U Q))).plus
    (timesInt (r*10^33) (mixT V P))).plus (timesInt (r*s*10^26) (mixT V Q))

def compactTail (n : ℤ) :=
  let a := 100*tipZ n*tipZ n
  let c := 100*tipZ n*invZ n
  (((timesInt a rampT).plus (timesInt (-a) (antiT hPos vPos).collect)).plus
    (timesInt c (antiT hPos yPos).collect)).plus (timesInt (-c) (antiT pPos vPos).collect)

def groupD (n : ℤ) := compactCombo (-n) n vNeg yNeg hPos pPos

def groupR (n : ℤ) : Track :=
  ((groupD n).plus (timesInt (10^21 * beginZ n * Jets.S) (leading hPos))).plus
    (timesInt (10^14 * beginZ n * n * Jets.S) (leading pPos))

def groupN (n : ℤ) := (compactCombo n (-n) hNeg pNeg vPos yPos).plus (compactTail n)

def proposal (p q : List ℤ) := Track.start [(B,p),(B+knot,q)]

def displacement : ℕ := 160103*10^39

def cropRow (U : Track) (n : ℕ) := (U.cut (B+n)).right displacement

def onRow (u : Track) (p q : List ℤ) (n : ℕ) :=
  cropRow (u.plus (timesInt (-(2*10^190)) (proposal p q))) n

def left (u : ℤ → Track) := timesInt 2 (u (-46790))
def center (u : ℤ → Track) :=
  ((timesInt 4 (u 7665)).plus (timesInt (-1) (u (-46790)))).plus (timesInt (-1) (u 62120))
def right (u : ℤ → Track) := timesInt 2 (u 62120)

def shortEnd : ℕ := 16*10^43
def longEnd : ℕ := 271*10^42

end Ruler170.GapNumeric
#print axioms Ruler170.GapNumeric.onRow
