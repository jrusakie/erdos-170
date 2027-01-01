module

public import Ruler170.ShiftExponent

/-! Una suma natural para el coste de todas las bandas. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

open Wide Wide.Kink Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

namespace Grid

def line6 (q : Spline.Line) (i : ℕ) := (100*q.c + q.m*i + 1000).toNat

theorem line6_ok (q : Spline.Line) (i : ℕ) :
    Spline.line q (Spline.start i) + 0.001 ≤ (line6 q i:ℝ)/10^6 := by
  have E : (100*q.c + q.m*i + 1000 : ℤ) ≤ (line6 q i:ℤ) := by unfold line6; omega
  have P : 100*(q.c:ℝ) + (q.m:ℝ)*i + 1000 ≤ (line6 q i:ℝ) := by exact_mod_cast E
  rw [Spline.line,Spline.start_eq]
  linarith only [P]

def roof (w : Spline.Zone) (i : ℕ) := max (line6 w.lower i) (line6 w.upper i)

theorem at_end (up : Bool) (w : Spline.Zone) (i : ℕ)
    (l : 5 ≤ i) (r : i ≤ 111) (h : roof w i ≤ 8300000) :
    AtEnd w (Spline.start i) (rate up) ((roof w i:ℝ)/10^6) ((expo up i:ℝ)/10^6) := by
  refine ⟨?_,?_,(line6_ok _ _).trans ?_,(line6_ok _ _).trans ?_,expo_ok up r⟩
  · rw [Spline.start_eq]
    have a : (5:ℝ) ≤ i := by exact_mod_cast l
    have b : (i:ℝ) ≤ 111 := by exact_mod_cast r
    constructor <;> linarith only [a,b]
  · have a : (roof w i:ℝ) ≤ 8300000 := by exact_mod_cast h
    exact ⟨by positivity,by linarith only [a]⟩
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (by norm_num)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (by norm_num)

def total (up : Bool) (w : Spline.Zone) :=
  (w.hi-w.lo)*((2*roof w w.lo^2 + roof w w.hi^2)*expo up w.lo +
    (roof w w.lo^2 + 2*roof w w.hi^2)*expo up w.hi)

def pay (n : ℕ) := (n:ℝ)/(600*10^18)

def admissible (w : Spline.Zone) :=
  decide (5 ≤ w.lo ∧ w.lo < w.hi ∧ w.hi ≤ 111 ∧ roof w w.lo ≤ 8300000 ∧ roof w w.hi ≤ 8300000)

theorem ticket (up : Bool) (w : Spline.Zone) (h : admissible w = true) :
    Ticket w (rate up) (pay (total up w)) := by
  obtain ⟨l,s,r,a,b⟩ := of_decide_eq_true h
  have i : (w.lo:ℝ) < w.hi := by exact_mod_cast s
  refine ⟨by rw [Spline.start_eq,Spline.start_eq]; linarith only [i],_,_,_,_,
    at_end up w w.lo l (s.le.trans r) a,at_end up w w.hi (l.trans s.le) r b,?_⟩
  apply le_of_eq
  rw [charge,pay,total,Spline.start_eq,Spline.start_eq,Nat.cast_mul,Nat.cast_sub s.le]
  push_cast
  ring

def scanBill : ℕ → List Spline.Zone → Bool
  | i,[] => decide (i = 111)
  | i,w::g => decide (i = w.lo) && admissible w && scanBill w.hi g

theorem account (up : Bool) {i : ℕ} {g : List Spline.Zone} (h : scanBill i g = true) :
    Ledger (rate up) i g (pay (g.map (total up)).sum) := by
  induction g generalizing i with
  | nil =>
    simp only [scanBill,decide_eq_true_eq] at h
    subst i
    simpa [pay] using (Ledger.nil (k := rate up))
  | cons w g ih =>
    simp only [scanBill,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.1.1,List.map_cons,List.sum_cons,show ∀ m n, pay (m+n) = pay m + pay n by
      intro m n; rw [pay,pay,pay,Nat.cast_add,add_div]]
    exact .cons (ticket up w h.1.2) (ih h.2)

end Grid

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.Grid.at_end
#check @Shift.Grid.ticket
#check @Shift.Grid.account
#print axioms Shift.Grid.at_end
#print axioms Shift.Grid.ticket
#print axioms Shift.Grid.account
