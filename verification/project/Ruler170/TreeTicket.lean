module

public import Ruler170.TreeFinal

/-!
# A rational description of all the required terminal objectives

The source of the exported rows is the same list that occurs
in the localization premise. Its interpretation is proved equal
to the real-valued list, including every inequality direction.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Branches.Trees
open Ruler170.Borel Harmonic Bernstein

open Ruler170.Localization

inductive Job
  | low (b : ℚ)
  | cap (l r b : ℚ)
  | slack (l b : ℚ)
  | moment (r u v w b : ℚ)
  | lowerStep (x v b : ℚ)
  | upperStep (x v b : ℚ)

def Job.read : Job → Fact
  | .low b => down initialWindow b
  | .cap l r b => up (closed l r) b
  | .slack l b => wasteUp (closed l 1) b
  | .moment r u v w b => down (polynomial r u v w) b
  | .lowerStep x v b => down (expr x v) b
  | .upperStep x v b => up (expr x v) b

structure Ticket where
  low : ℚ
  pos : ℚ
  sq : ℚ
  fst : ℚ
  f30 : ℚ
  g16 : ℚ
  g18 : ℚ
  top : ℚ
  l18 : ℚ
  l20 : ℚ
  u18 : ℚ
  u20 : ℚ
  u22 : ℚ
  d3 : ℚ
  d4 : ℚ
  d5 : ℚ
  r : ℚ
  s : ℚ
  u : ℚ
  v : ℚ

namespace Ticket
variable (a : Ticket)

def leaf : Leaf :=
  ⟨a.low,a.pos,a.sq,a.fst,a.f30,a.g16,a.g18,a.top,a.l18,a.l20,a.u18,a.u20,a.u22⟩

def pick : Pick := ⟨a.d3,a.d4,a.d5,a.r,a.s,a.u,a.v⟩

def a₁ : ℚ := 2478679750696125 / 2251799813685248
def a₂ : ℚ := 2689732057758875 / 2251799813685248
def a₃ : ℚ := 180088953902875 / 140737488355328

def jobs : List Job :=
  [.low a.low,.cap 0 0.05 0.63028717,
   .moment a.r 0 (-1) 0 (-(min a.fst 0.004616)),
   .moment a.s a.u a.v (-1) (1/10^14-a.sq),
   .cap 0.015 0.16 (a.low*0.109788),.cap 0.02 0.16 (a.low*0.050249),
   .cap 0.025 0.16 (a.low*0.029782),
   .cap 0.03 a.d3 (min (a.low*0.019933) a.f30),
   .cap 0.035 0.16 (a.low*0.014121),.cap 0.04 a.d4 (a.low*0.010457),
   .cap 0.05 a.d5 (min 0.004008 a.g16),
   .cap 0.05 0.18 (min 0.004031 a.g18),.cap 0.05 0.20 0.007665,
   .cap 0.06 0.16 0.002731,.cap 0.08 0.16 0.001507,
   .cap 0.10 0.16 0.000956,.cap 0.12 0.16 0.000679,
   .cap 0.14 0.16 0.000645,.cap 0 0.16 a.top,
   .slack 0.16 (min 0.000735 (2*a.low*0.00059053)),
   .slack 0.20 (min 0.000301 (2*a.low*0.00024125)),
   .slack 0.40 0.000095,
   .lowerStep 0.18 a₁ a.l18,.lowerStep 0.20 a₂ a.l20,
   .upperStep 0.18 a₁ a.u18,.upperStep 0.20 a₂ a.u20,.upperStep 0.22 a₃ a.u22]

theorem same : a.jobs.map Job.read = raw a.leaf a.pick := by
  norm_num [jobs,Job.read,leaf,pick,raw,a₁,a₂,a₃,c₁,c₂,c₃,Rat.cast_min]

end Ticket
end Ruler170.Branches.Trees
#print axioms Ruler170.Branches.Trees.Ticket.same
