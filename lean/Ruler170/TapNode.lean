module

public import Ruler170.TapHorner

/-! Lectura de la segunda y la cuarta primitivas con error entero uniforme. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

structure Node where
  two : ℤ
  four : ℤ

def atChart (d : ℤ) (p : Panel) (t : Tower (List ℤ)) (j : ℤ) : Node :=
  let v := nextDen (nextDen d)
  let w := nextDen (nextDen v)
  ⟨hor (numer p j) (denom p) (lower v t.two),hor (numer p j) (denom p) (lower w t.four)⟩

def walk (d : ℤ) (e : Tower ℤ) : List Panel → ℤ → Node
  | [], j => atChart d tip (grow tip e) j
  | p::ps, j => if j ≤ place p.r then atChart d p (grow p e) j
    else walk d (finish (grow p e)) ps j

def node (T : Table) (j : ℤ) :=
  if j < place knot then (⟨0,0⟩ : Node) else walk T.den nilState T.rows j

structure Near (N : Node) (u : Tower ℝ) : Prop where
  two : |(N.two:ℝ) - scale*u.two| ≤ 64
  four : |(N.four:ℝ) - scale*u.four| ≤ 64

variable {p : Panel} {d j : ℤ} {T : Table} {i : ℕ} {ps : List Panel}

theorem next_pos (D : (0:ℝ) < d) : (0:ℝ) < nextDen d := by
  have H := base_pos
  have W : 0 < (factorial:ℝ) := by
    unfold factorial
    exact_mod_cast Nat.factorial_pos 32
  simp only [nextDen,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  positivity

theorem read_near (v : p.valid = true) (D : (0:ℝ) < d) (t : site j ∈ hull p)
    {z : List ℤ} (h : z.length ≤ 32) :
    |(hor (numer p j) (denom p) (lower d z):ℝ) - scale * readPoly d p z (site j)| ≤ 64 := by
  have E := hor_cost (x := numer p j) (denom_pos v) D (by rw [numer_eq]; exact unit_abs v t) z
  rw [numer_eq] at E
  exact E.trans (by exact_mod_cast (show 2*z.length ≤ 64 by omega))

theorem chart_near (v : p.valid = true) (D : (0:ℝ) < d) (t : site j ∈ hull p) (e : Tower ℤ) :
    Near (atChart d p (grow p e) j) (chart d p (grow p e) (site j)) := by
  have h : p.z.length ≤ 28 := (of_decide_eq_true v).2
  have q := next_pos (next_pos D)
  exact ⟨read_near (z := (grow p e).two) v q t (by simp only [grow,integrate_len]; omega),
    read_near (z := (grow p e).four) v (next_pos (next_pos q)) t (by
      simp only [grow,integrate_len]; omega)⟩

theorem walk_near (h : chain i ps = true) (D : (0:ℝ) < d)
    (l : Enclose.edge i ≤ site j) (u : site j ≤ 3) (e : Tower ℤ) :
    Near (walk d e ps j) (through d e ps (site j)) := by
  induction ps generalizing i e with
  | nil =>
    have H : i = B := of_decide_eq_true h
    rw [H] at l
    have R : Enclose.edge tip.r = 3 := by norm_num [Enclose.edge,tip,B]
    rw [walk,through]
    exact chart_near tip_ok D ⟨l,u.trans_eq R.symm⟩ e
  | cons p ps ih =>
    obtain ⟨rfl,v,k⟩ := Chain.cons h
    have E : j ≤ place p.r ↔ site j ≤ Enclose.edge p.r := by rw [← site_le,place_eq]
    rw [walk,through]
    by_cases q : j ≤ place p.r
    · rw [ite_eq_left q,ite_eq_left (E.mp q)]
      exact chart_near v D ⟨l,E.mp q⟩ e
    rw [ite_eq_right q,ite_eq_right (mt E.mpr q)]
    exact ih k (le_of_not_ge (mt E.mpr q)) (finish (grow p e))

theorem node_near (h : chain knot T.rows = true) (D : (0:ℝ) < T.den) (u : site j ≤ 3) :
    Near (node T j) (tower T (site j)) := by
  have E : j < place knot ↔ site j < Enclose.edge knot := by rw [← site_lt,place_eq]
  rw [node,tower]
  by_cases q : j < place knot
  · rw [ite_eq_left q,ite_eq_left (E.mp q)]
    constructor <;> norm_num [state,nilState]
  rw [ite_eq_right q,ite_eq_right (mt E.mpr q)]
  exact walk_near h D (le_of_not_gt (mt E.mpr q)) u nilState

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.read_near
#check @Cubic.node_near
#print axioms Cubic.read_near
#print axioms Cubic.node_near
