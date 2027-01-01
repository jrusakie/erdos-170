module

public import Ruler170.ExactSystem

/-!
# Endpoints and means of the moving mesh

All cells include their left endpoint. Only the last one includes the
right endpoint. A query exactly at an internal node therefore reads just
one value, although an integral allows either convention.
-/

@[expose] public section
open MeasureTheory Set Matrix Finset

namespace Ruler170.Exact
open PolynomialTrial Stationary Stationary.Mesh Elimination

def segment (l r : ℚ) (closed : Bool) (p : Poly) : Curve :=
  [⟨⟨l,true⟩,p⟩,⟨⟨r,!closed⟩,-p⟩]

theorem val_segment {l r : ℚ} (h : l ≤ r) (closed : Bool) (p : Poly) (x : ℝ) :
    Curve.val (segment l r closed p) x =
    (if closed then Icc (l:ℝ) r else Ico (l:ℝ) r).indicator p.val x := by
  have H : (l:ℝ) ≤ r := by exact_mod_cast h
  simp only [segment,Curve.val_cons,Curve.val_nil,add_zero,Gate.val,Poly.neg]
  rcases lt_or_ge x (l:ℝ) with e|e
  · have u : x < r := e.trans_le H
    cases closed <;> simp [Cut.onR,not_le.mpr e,not_le.mpr u,not_lt.mpr u.le,indicator]
  rcases lt_trichotomy x (r:ℝ) with u|u|u
  · cases closed <;> simp [Cut.onR,e,u,u.le,not_le.mpr u,not_lt.mpr u.le,indicator]
  · subst x
    cases closed <;> simp [Cut.onR,e,indicator]
  cases closed <;> simp [Cut.onR,e,u,u.le,not_le.mpr u,not_lt.mpr u.le,indicator]

namespace Moving

def width (s : ℚ) : ℚ := (1-s)/400

def start (s : ℚ) (i : Idx) : ℚ := s + i.val * width s

def block (s : ℚ) (i : Idx) (v : ℚ) : Curve :=
  segment (start s i) (start s i + width s) (decide (i.val = 399)) (.scalar v)

def stairs (s : ℚ) (v : Values) : Curve :=
  tabulate v fun w ↦ Curve.collect fun i ↦ block s i (w i)

def avg (s : ℚ) (f : Curve) (i : Idx) : ℚ :=
  f.total (start s i) (start s i + width s) / width s

def action (s : ℚ) (f : Curve) (M : Mat) : Curve :=
  tabulate (avg s f) fun u ↦ stairs s (M *ᵥ u)

def response (s : ℚ) (f : Curve) (S : System) : Curve :=
  tabulate (avg s f) fun u ↦ tabulate (S.N *ᵥ u) fun v ↦ stairs s (S.M *ᵥ v)

variable {s : ℚ} (hs : (s:ℝ) ∈ axis)

theorem cast_width (q : ℚ) : (width q:ℝ) = dx q := by
  simp [width,dx]

theorem cast_start (q : ℚ) (i : Idx) : (start q i:ℝ) = left q i := by
  simp only [start,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,cast_width,left]

include hs

theorem le (i : Idx) : start s i ≤ start s i + width s := by
  apply le_add_of_nonneg_right
  have h : 0 < (width s:ℝ) := (cast_width s).symm ▸ (Mesh.width hs).1
  exact_mod_cast h.le

theorem block_val (i : Idx) (v : ℚ) (t : ℝ) : Curve.val (block s i v) t =
    ((grid hs).part i).indicator (fun _ ↦ (v:ℝ)) t := by
  rw [block,val_segment (le hs i)]
  have e : Poly.val (.scalar v) = fun _ ↦ (v:ℝ) := funext fun x ↦ Poly.scalar_eq x v
  simp only [Rat.cast_add,cast_width,cast_start,decide_eq_true_eq,e,grid,cell]

theorem stairs_val (v : Values) : Curve.val (stairs s v) = (grid hs).step (liftVec v) := by
  funext t
  rw [stairs,tabulate_eq,Curve.val_collect,Cells.step]
  exact sum_congr rfl fun i _ ↦ block_val hs i (v i) t

theorem avg_val (f : Curve) : liftVec (avg s f) = (grid hs).avg f.val := by
  funext i
  have H : left (s:ℝ) i ≤ left s i + dx s := le_add_of_nonneg_right (Mesh.width hs).1.le
  rw [liftVec,avg,Rat.cast_div,Curve.total_val _ _ _ (le hs i),Rat.cast_add,
    cast_start,cast_width,intervalIntegral.integral_of_le H,Cells.avg]
  change _ = (∫ t in cell (s:ℝ) i, Curve.val f t) / _
  unfold cell
  split
  · rw [integral_Icc_eq_integral_Ioc]
  · rw [integral_Ico_eq_integral_Ioc]

theorem action_val (f : Curve) (M : Mat) :
    Curve.val (action s f M) = (grid hs).step (liftMat M *ᵥ (grid hs).avg f.val) := by
  rw [action,tabulate_eq,stairs_val hs,lift_action,avg_val hs]

theorem response_val (f : Curve) (S : System) :
    Curve.val (response s f S) =
      (grid hs).step (liftMat S.M *ᵥ (liftMat S.N *ᵥ (grid hs).avg f.val)) := by
  rw [response,tabulate_eq,tabulate_eq,stairs_val hs,lift_action,lift_action,avg_val hs]

end Moving
end Ruler170.Exact

#print axioms Ruler170.Exact.Moving.response_val
