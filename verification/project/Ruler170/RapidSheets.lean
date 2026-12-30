module

public import Ruler170.RapidConvolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Agrupación por nudo antes de volver a la base ordinaria. Un solo factorial limpia todas las divisiones. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

def collect (a : Knot) : Sheet → Sheet
  | [] => [a]
  | b::u => if a.1 = b.1 then (a.1,add a.2 b.2)::u else b::collect a u

def unionAt (u : Sheet) := u.foldr collect []
def height : Sheet → ℕ
  | [] => 0
  | p::u => max p.2.length (height u)

theorem collect_ok (a : Knot) (u : Sheet) (x : ℝ) :
    beams (collect a u) x = beam a x + beams u x := by
  induction u with
  | nil => rw [collect,beams_cons]
  | cons b u ih =>
    rw [collect,beams_cons b]
    split
    · next e =>
      simp only [beams_cons,beam,E_add,e]
      split <;> ring
    rw [beams_cons,ih]
    ring

theorem unionAt_ok (u : Sheet) (x : ℝ) : beams (unionAt u) x = beams u x := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change beams (collect a (unionAt u)) x = _
    rw [collect_ok,ih,beams_cons]

theorem lower_ok (n : ℕ) (u : Sheet) (x : ℝ) (h : height u ≤ n) :
    lines (u.map (lowerKnot n)) x = (n.factorial:ℝ) * beams u x := by
  induction u with
  | nil => simp [lines_nil,beams_nil]
  | cons a u ih =>
    rw [height,max_le_iff] at h
    rw [List.map_cons,lines_cons,lowered n a x h.1,ih h.2,beams_cons,mul_add]

structure Chart where
  den : ℕ
  pos : 0 < den
  list : Sheet

namespace Chart

noncomputable def val (f : Chart) (x : ℝ) := lines f.list x / f.den

theorem positive (f : Chart) : (0:ℝ) < f.den := by exact_mod_cast f.pos

def const (k : ℤ) (p : Row) : Chart := ⟨1,by decide,[(k,p)]⟩

theorem scalar (k : ℤ) (a : ℤ) {x : ℝ} (h : (k:ℝ) ≤ x) :
    (const k [a]).val x = (a:ℝ) := by
  simp [val,const,lines_cons,ray,h,eval,lines_nil]

def scaled (a : ℤ) (u : Sheet) : Sheet := u.map fun p ↦ (p.1,mul a p.2)

theorem lines_scaled (a : ℤ) (u : Sheet) (x : ℝ) :
    lines (scaled a u) x = a*lines u x := by
  induction u with
  | nil => simp [scaled,lines_nil]
  | cons j u ih =>
    change lines ((j.1,mul a j.2)::scaled a u) x = _
    rw [lines_cons,ih,lines_cons,mul_add]
    simp only [ray,eval_mul]
    split <;> simp

def scale (a : ℤ) (d : ℕ) (hd : 0 < d) (f : Chart) : Chart :=
  ⟨d*f.den,Nat.mul_pos hd f.pos,scaled a f.list⟩

def plus (f g : Chart) : Chart :=
  ⟨f.den*g.den,Nat.mul_pos f.pos g.pos,scaled g.den f.list ++ scaled f.den g.list⟩

theorem scale_val (a : ℤ) (d : ℕ) (hd : 0 < d) (f : Chart) (x : ℝ) :
    (f.scale a d hd).val x = (a:ℝ)/d * f.val x := by
  rw [val,scale,val]
  simp only [Nat.cast_mul,lines_scaled,div_mul_div_comm]

theorem plus_val (f g : Chart) (x : ℝ) :
    (f.plus g).val x = f.val x + g.val x := by
  simp only [val,plus,lines_append,lines_scaled,Nat.cast_mul,Int.cast_natCast]
  have F := f.positive
  have G := g.positive
  field_simp

def productAt (d : ℕ) (hd : 0 < d) (f g : Chart) : Chart :=
  let v := unionAt (pairs (unionAt (f.list.map liftKnot)) (unionAt (g.list.map liftKnot)))
  let n := height v
  ⟨d*n.factorial*(f.den*g.den),
    Nat.mul_pos (Nat.mul_pos hd (Nat.factorial_pos n)) (Nat.mul_pos f.pos g.pos),
    v.map (lowerKnot n)⟩

theorem unscaled_val (d : ℕ) (hd : 0 < d) (f g : Chart) (t : ℝ) :
    (productAt d hd f g).val t = (∫ x, f.val x * g.val (t-x)) / d := by
  have h := (all_beams (unionAt (f.list.map liftKnot)) (unionAt (g.list.map liftKnot)) t).2
  simp only [unionAt_ok,beams_lift] at h
  let v := unionAt (pairs (unionAt (f.list.map liftKnot)) (unionAt (g.list.map liftKnot)))
  have p : (0:ℝ) < (height v).factorial := by exact_mod_cast Nat.factorial_pos (height v)
  simp only [val,productAt,Nat.cast_mul,lower_ok _ _ _ le_rfl,unionAt_ok,← h,
    div_mul_div_comm,integral_div]
  unfold v at p
  have df := f.positive
  have dg := g.positive
  have dv : (0:ℝ) < d := by exact_mod_cast hd
  field_simp

theorem product_val (d : ℕ) (hd : 0 < d) (f g : Chart) (t : ℝ) :
    (productAt d hd f g).val (d*t) = ∫ x, f.val (d*x) * g.val (d*(t-x)) := by
  have p : (0:ℝ) < d := by exact_mod_cast hd
  rw [unscaled_val]
  let F (z : ℝ) := f.val z * g.val (d*t-z)
  have e : (fun x ↦ f.val (d*x) * g.val (d*(t-x))) = (fun x ↦ F (d*x)) := by
    funext x
    rw [mul_sub]
  rw [e,Measure.integral_comp_mul_left F,smul_eq_mul,abs_of_pos (inv_pos.mpr p),
    inv_mul_eq_div]

end Chart

end Ruler170.Rapid
#print axioms Ruler170.Rapid.Chart.product_val
