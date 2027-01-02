module

public import Ruler170.JointChecks

/-! Pendientes físicas, límites laterales y cota del módulo de cada panel. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

def rise (d : ℤ) (p : Panel) (x : ℝ) :=
  eval (Enclose.up p.z) (arg p x) / ((d:ℝ) * extent p)

def Table.der (T : Table) := pieces (rise T.den) T.rows

variable {p : Panel}

theorem extent_pos (v : p.valid = true) : (0:ℝ) < extent p := by
  rw [extent,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact sub_pos.mpr (by exact_mod_cast Enclose.valid p v)

theorem chart_D (p : Panel) (x : ℝ) :
    HasDerivAt (arg p) (2*(B:ℝ)/extent p) x := by
  simp only [extent,Int.cast_sub,Int.cast_natCast]
  simpa only [mul_one] using!
    ((((hasDerivAt_id' x).const_mul (2*(B:ℝ))).sub_const ((p.l:ℝ)+p.r)).div_const
      ((p.r:ℝ)-p.l))

theorem poly_D (d : ℤ) (p : Panel) (x : ℝ) :
    HasDerivAt (poly d p) (rise d p x) x := by
  have E := ((eval_D p.z (arg p x)).comp x (chart_D p x)).div_const (d:ℝ)
  have L : rise d p x = eval (Enclose.step p.z) (arg p x) * (2*(B:ℝ)/extent p) / d := by
    rw [rise,Enclose.up,eval_mul,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  exact L.symm ▸ E

theorem poly_cont (d : ℤ) (p : Panel) : Continuous (poly d p) :=
  continuous_iff_continuousAt.mpr fun x ↦ (poly_D d p x).continuousAt

theorem rise_cont (d : ℤ) (p : Panel) : Continuous (rise d p) := by
  have c := continuous_iff_continuousAt.mpr (fun x ↦ (eval_D (Enclose.up p.z) x).continuousAt)
  exact (c.comp (continuous_iff_continuousAt.mpr fun x ↦
    (chart_D p x).continuousAt)).div_const _

theorem left_eval (z : List ℤ) : eval z (-1) = (leftValue z:ℝ) := by
  induction z with
  | nil => simp [eval,leftValue]
  | cons a t ih => rw [eval,leftValue,ih,Int.cast_sub]; ring

theorem right_eval (z : List ℤ) : eval z 1 = (z.sum:ℝ) := by
  induction z with
  | nil => simp [eval]
  | cons a t ih => rw [eval,List.sum_cons,ih,Int.cast_add,one_mul]

theorem left_poly (v : p.valid = true) (d : ℤ) :
    poly d p (Enclose.edge p.l) = (leftValue p.z:ℝ)/d := by
  have a : arg p (Enclose.edge p.l) = -1 := by
    have H := base_pos
    have F := extent_pos v
    rw [extent,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at F
    rw [arg,Enclose.edge]
    field_simp
    ring
  rw [poly,a,left_eval]

theorem right_poly (v : p.valid = true) (d : ℤ) :
    poly d p (Enclose.edge p.r) = (p.z.sum:ℝ)/d := by
  have a : arg p (Enclose.edge p.r) = 1 := by
    have H := base_pos
    have F := extent_pos v
    rw [extent,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at F
    rw [arg,Enclose.edge]
    field_simp
    ring
  rw [poly,a,right_eval]

theorem unit_abs (v : p.valid = true) {x : ℝ} (t : x ∈ hull p) : |arg p x| ≤ 1 := by
  obtain ⟨l,r⟩ := unit_arg v t
  rw [Int.cast_neg] at l
  exact (mul_le_mul_iff_right₀ unit_pos).mp (by
    rw [mul_one,← abs_of_pos unit_pos,← abs_mul,abs_of_pos unit_pos]
    exact abs_le.mpr ⟨l,r⟩)

theorem poly_abs (z : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |eval z x| ≤ (magnitude z:ℝ) := by
  induction z with
  | nil => simp [eval,magnitude]
  | cons a t ih =>
    rw [eval,magnitude,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_abs]
    refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @poly_D
#check @left_poly
#check @right_poly
#check @poly_abs
#print axioms poly_D
#print axioms left_poly
#print axioms right_poly
#print axioms poly_abs
