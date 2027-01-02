module

public import Ruler170.PriceScan

/-! Certificados de interpolación por rampas. La variación es la suma absoluta de las pendientes añadidas. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Polygon

abbrev Nodes := List (ℕ × ℤ)
def loc (i : ℕ) := i * 10^41
def place (i : ℕ) := edge (loc i)
def hinge (a x : ℝ) := max (x-a) 0
def coeff (k : ℤ) := (k:ℝ)/(10:ℝ)^7

def line : Nodes → ℝ → ℝ
  | [],_ => 0
  | (a,k)::d,x => coeff k * hinge (place a) x + line d x

def code (d : Nodes) : Train := d.map fun z ↦ (loc z.1,[0,z.2*10^173])

def form (a : ℤ) (d : Nodes) := Track.start ((0,[a*10^173]) :: code d)

def full : Nodes → ℤ
  | [] => 0
  | (_,k)::d => |k| + full d

def front : Nodes → ℤ
  | [] => 0
  | (i,k)::d => (if i < 1602 then |k| else 0) + front d

def Valid (d : Nodes) (n : ℤ) :=
  decide (full d ≤ n*10^7) && decide (front d ≤ 10^8) && d.all (fun z ↦ decide (1600 ≤ z.1))

def diff (u v : Track) := u.plus (GapNumeric.timesInt (-1) v)

def high := GapNumeric.timesInt (-1) ((mulT hNeg pPos).plus (mulT pNeg hPos))
def last := diff (mulT vPos pPos) (mulT yPos hPos)
def low := (diff (mulT vNeg pPos) (mulT yNeg hPos)).plus (last.right B)

def errorT (u : Track) (i : ℕ) (a : ℤ) (d : Nodes) :=
  GapNumeric.timesInt 1000 (diff u ((form a d).right i))

theorem code_eq (d : Nodes) (x : ℝ) : read (code d) x = 10^180 * line d x := by
  induction d with
  | nil => simp [code,read_nil,line]
  | cons z d ih =>
    obtain ⟨i,k⟩ := z
    change read ((loc i,[0,k*10^173]) :: code d) x = _
    rw [read_cons,ih,line,atom]
    dsimp only
    rcases le_or_gt (edge (loc i)) x with e|e
    · rw [ite_eq_left e,hinge,place,max_eq_left (sub_nonneg.mpr e)]
      norm_num [E,val,coeff]
      ring
    rw [ite_eq_right e.not_ge,hinge,place,max_eq_right (sub_nonpos.mpr e.le)]
    ring

theorem form_eq (a : ℤ) (d : Nodes) {x : ℝ} (h : 0 ≤ x) :
    read (form a d).seq x = 10^180 * (coeff a + line d x) := by
  change read ((0,[a*10^173]) :: code d) x = _
  rw [read_cons,code_eq,atom,ite_eq_left (show edge (0:ℕ) ≤ x by simpa [edge] using h)]
  norm_num [E,val,coeff]
  ring

theorem difference (u v : Track) (x : ℝ) :
    read (diff u v).seq x = read u.seq x - read v.seq x := by
  change read (u.seq ++ scale (-1) v.seq) x = _
  rw [read_add,read_scale,Int.cast_neg,Int.cast_one]
  ring
end Polygon

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Polygon.form_eq
#check @Polygon.difference
#print axioms Polygon.form_eq
#print axioms Polygon.difference
