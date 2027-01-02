module

public import Ruler170.ShiftAffine

/-! Lectura de la aproximación diferenciable con un único quiebro explícito. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section

namespace Spline
open Ruler170.Affine.Spill

def pivot := B-knot
def coef (j : ℤ) := (j:ℝ) / 10^14

def model (d : Data) (j : ℤ) (x : ℝ) :=
  value d x + coef j * Polygon.hinge (edge pivot) x

def code (d : Data) (j : ℤ) :=
  (pivot,[0,j*10^76]) :: (0,d.head) :: raise (raise d.steps)

def encode (d : Data) (j : ℤ) := Track.start (scale (10^90) (code d j))

def errorT (U : Track) (i : ℕ) (d : Data) (j : ℤ) :=
  GapNumeric.timesInt (10^11) (Polygon.diff U ((encode d j).right i))

theorem code_eq (d : Data) (j : ℤ) {x : ℝ} (p : 0 ≤ x) :
    read (encode d j).seq x = (10:ℝ)^180 * model d j x := by
  change read (scale (10^90) (code d j)) x = _
  rw [read_scale,code,read_cons,read_cons,atom,atom]
  have z : edge 0 = 0 := by norm_num [edge]
  dsimp only
  rw [z,ite_eq_left p,sub_zero,model,value,Polygon.hinge,coef]
  rcases le_or_gt (edge pivot) x with h|h
  · rw [ite_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    norm_num [E,val]
    ring
  rw [ite_eq_right h.not_ge,max_eq_right (sub_nonpos.mpr h.le)]
  push_cast
  ring

theorem accuracy {t : ℝ} (p : 0 ≤ t) {i : ℕ} {d : Data} {j : ℤ} {U : Track}
    {l r : ℕ} (e : Verified (errorT U i d j) [⟨l,r,10⟩])
    (m : edge i + t ∈ Icc (edge (tick l)) (edge (tick r))) :
    |read U.seq (edge i + t) / (10:ℝ)^180 - model d j t| ≤ 1e-12 := by
  have H := e ⟨l,r,10⟩ List.mem_cons_self _ m
  change |read (scale (10^11) (Polygon.diff U ((encode d j).right i)).seq)
    (edge i+t) / (10:ℝ)^180| + 4e-12 ≤ (10:ℕ)/ (100:ℝ) at H
  rw [read_scale,Polygon.difference] at H
  have Q : read ((encode d j).right i).seq (edge i+t) =
      10^180*model d j t := by
    change read (shift i (encode d j).seq) (edge i+t) = _
    rw [read_shift,add_sub_cancel_left,code_eq _ _ p]
  rw [Q] at H
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat,Int.cast_pow] at H
  rw [abs_le]
  have J := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1 / 250000000000)).trans H
  constructor <;> linarith only [abs_le.mp J]

def last := mulT vPos hPos
def low := (mulT vNeg hPos).plus (last.right B)
def high := mulT hNeg hPos

def Accurate (f : ℝ → ℝ) (d : Data) (j : ℤ) :=
  ∀ x ∈ Icc (0:ℝ) 1.16, |f x - model d j x| ≤ 1e-11

end Spline

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Spline.code_eq
#check @Spline.accuracy
#print axioms Spline.code_eq
#print axioms Spline.accuracy
