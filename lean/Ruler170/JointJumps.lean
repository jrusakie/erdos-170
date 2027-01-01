module

public import Ruler170.JointActive

/-! Extensión acotada de una traza y coste de la lista de saltos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Passage
variable (w : Passage) {a b y : ℝ} {u : ℕ × ℤ}

def turned : Passage → Bool
  | .plus => false
  | .minus => false
  | .total => true

def move : Passage → ℕ → ℝ
  | .plus,n => Enclose.edge n
  | .minus,n => -Enclose.edge n
  | .total,n => Enclose.edge n

def jump (d : ℤ) (u : ℕ × ℤ) : Jump where
  reflect := w.turned
  offset := w.move u.1
  value y := max (-(w.expense d u)) (min (w.expense d u) (w.claim d u y))
  meas := by cases w <;> simp only [claim,coeff,mark] <;> fun_prop
  cap := w.expense d u
  abs y := by
    have H := w.expense_nonneg d u
    exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith only [H]) (min_le_left ..)⟩

theorem jump_line (d : ℤ) (u : ℕ × ℤ) (y : ℝ) :
    (w.jump d u).line y = w.mark u.1 y := by cases w <;> rfl

theorem jump_value (d : ℤ) (q : y ∈ mesh) (e : w.mark u.1 y ∈ mesh)
    (l : knot ≤ u.1) (r : u.1 ≤ B) :
    (w.jump d u).value y = w.claim d u y := by
  obtain ⟨f,g⟩ := abs_le.mp (w.claim_bound d q e l r)
  simp only [jump,min_eq_right g,max_eq_right f]

theorem jump_eq (d : ℤ) (p : a ∈ mesh) (s : b ∈ mesh) (q : y ∈ mesh)
    (l : knot ≤ u.1) (r : u.1 ≤ B) :
    (w.jump d u).stepOn a b y = (u.2:ℝ) * w.meter d a b y u.1 := by
  simp only [Jump.stepOn,indicator,mem_preimage,jump_line,meter,hit]
  by_cases h : w.mark u.1 y ∈ Ioc a b
  · rw [ite_eq_left h,ite_eq_left h,w.jump_value d q (mesh_mid p s h) l r,claim]
    ring
  rw [ite_eq_right h,ite_eq_right h]
  ring

def jumps (T : Table) := (nodes 0 T.rows).map (w.jump T.den)

theorem jump_sum (T : Table) (c : chain knot T.rows = true)
    (p : a ∈ mesh) (s : b ∈ mesh) (q : y ∈ mesh) :
    ((w.jumps T).map (fun J ↦ J.stepOn a b y)).sum = w.events T.den 0 T.rows a b y := by
  rw [jumps,List.map_map,events]
  congr 1
  apply List.map_congr_left
  intro u h
  obtain ⟨l,r⟩ := node_range c h
  exact w.jump_eq T.den p s q l r

theorem price_list (d : ℤ) (us : List (ℕ × ℤ)) :
    ((us.map (w.jump d)).map Jump.cap).sum = w.price * ((us.map (toll w.free)).sum:ℝ) / |(d:ℝ)| := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Int.cast_add]
    change w.expense d u + _ = _
    rw [expense,mul_add,add_div]

theorem price_eq (T : Table) (p : (0:ℝ) < T.den) :
    ((w.jumps T).map Jump.cap).sum = w.price * T.charge w.free := by
  rw [jumps,price_list,abs_of_pos p,Table.charge,mul_div_assoc]

end Passage

def crosses (js : List Jump) (a b y : ℝ) := (js.map (fun J ↦ J.stepOn a b y)).sum

theorem passage_change (w : Passage) (T : Table) (c : chain knot T.rows = true)
    {a b : ℝ} (p : a ∈ mesh) (q : b ∈ mesh) (h : a ≤ b) :
    ∀ᵐ y ∂volume.restrict mesh, w.original T.den T.rows y b - w.original T.den T.rows y a =
      (∫ x in Ioc a b, w.density T.den T.rows y x) + crosses (w.jumps T) a b y := by
  filter_upwards [w.increments T c h,ae_restrict_mem (show MeasurableSet mesh from measurableSet_Icc)]
    with y e s
  rw [e,crosses,w.jump_sum T c p q s]

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Passage.price_eq
#check @passage_change
#print axioms Passage.price_eq
#print axioms passage_change
