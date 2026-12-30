module

public import Ruler170.RapidBound

/-! Resultados racionales del lector, con los dos extremos incluidos. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

def sampleRow (x : ℤ) : Row → ℤ
  | [] => 0
  | a::p => a + x*sampleRow x p

theorem sampleRow_ok (x : ℤ) (p : Row) : (sampleRow x p:ℝ) = eval p x := by
  induction p with
  | nil => simp [eval,sampleRow]
  | cons a p ih => rw [sampleRow,eval,Int.cast_add,Int.cast_mul,ih]

namespace Chart

def sample (f : Chart) (x : ℤ) : ℚ := (sampleRow x (active x f.list):ℚ)/f.den

theorem sample_ok (f : Chart) (x : ℤ) : (f.sample x : ℝ) = f.val x := by
  rw [sample,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,sampleRow_ok,
    active_ok f.list (x:=(x:ℝ)) (by simp),val]

def bounded (f : Chart) (n : ℕ) (l r : ℤ) (e : ℚ) : Bool :=
  inspect n f.list l r ⌊e*f.den⌋

theorem bound {f : Chart} {n : ℕ} {l r : ℤ} {e : ℚ} (h : f.bounded n l r e = true)
    {x : ℝ} (v : x ∈ Icc (l:ℝ) r) : |f.val x| ≤ (e:ℝ) := by
  have K : (⌊e*f.den⌋:ℝ) ≤ (e:ℝ)*f.den := by
    exact_mod_cast Int.floor_le (e*f.den)
  rw [val,abs_div,abs_of_pos f.positive,div_le_iff₀ f.positive]
  exact (inspect_ok h v).trans K

def sub (f g : Chart) : Chart := f.plus (g.scale (-1) 1 (by decide))

theorem sub_val (f g : Chart) (x : ℝ) : (f.sub g).val x = f.val x - g.val x := by
  rw [sub,plus_val,scale_val]
  norm_num
  ring

def allAt (k : ℤ) : Sheet → Sheet
  | [] => []
  | j::u => (max k j.1,j.2)::allAt k u

theorem allAt_ok (k : ℤ) (u : Sheet) (x : ℝ) :
    lines (allAt k u) x = if (k:ℝ) ≤ x then lines u x else 0 := by
  induction u with
  | nil => simp [allAt,lines_nil]
  | cons j u ih =>
    rw [allAt,lines_cons,ih,lines_cons]
    simp only [ray,Int.cast_max,max_le_iff]
    by_cases h : (k:ℝ) ≤ x <;> simp [h]

def band (k l : ℤ) (f : Chart) : Chart :=
  ⟨f.den,f.pos,allAt k f.list ++ scaled (-1) (allAt l f.list)⟩

theorem band_ok (k l : ℤ) (f : Chart) (x : ℝ) :
    (f.band k l).val x =
      ((if (k:ℝ) ≤ x then f.val x else 0) - (if (l:ℝ) ≤ x then f.val x else 0)) := by
  simp only [band,val,lines_append,lines_scaled,allAt_ok,Int.cast_neg,Int.cast_one]
  split_ifs <;> ring

def invert (u : Sheet) : Sheet := u.map fun j ↦ (-j.1,mul (-1) (turn j.2))

def turned (k l : ℤ) (f : Chart) : Chart :=
  ⟨f.den,f.pos,invert (allAt k f.list) ++ scaled (-1) (invert (allAt l f.list))⟩

def activeTop : Sheet → Row
  | [] => []
  | j::u => add j.2 (activeTop u)

theorem invert_ok (k : ℤ) (u : Sheet) {x : ℝ} (h : ∀ i : ℤ, -x ≠ i) :
    lines (invert (allAt k u)) x =
      lines (allAt k u) (-x) - eval (activeTop u) (-x) := by
  induction u with
  | nil => simp [invert,allAt,lines_nil,activeTop,eval]
  | cons j u ih =>
    change lines ((-max k j.1,mul (-1) (turn j.2))::invert (allAt k u)) x = _
    rw [allAt,lines_cons,ih,lines_cons,activeTop,eval_add]
    simp only [ray,Int.cast_neg,eval_mul,turn_ok,Int.cast_one]
    rcases (h (max k j.1)).lt_or_gt with a|a
    · rw [ite_eq_left (by linarith : -((max k j.1:ℤ):ℝ) ≤ x),ite_eq_right a.not_ge]
      ring
    rw [ite_eq_right (by linarith : ¬ -((max k j.1:ℤ):ℝ) ≤ x),ite_eq_left a.le]
    ring

theorem turned_ok (k l : ℤ) (f : Chart) {x : ℝ} (h : ∀ i : ℤ, -x ≠ i) :
    (f.turned k l).val x = (f.band k l).val (-x) := by
  simp only [turned,band,val,lines_append,lines_scaled,Int.cast_neg,Int.cast_one,
    invert_ok k f.list h,invert_ok l f.list h]
  ring

end Chart

end Ruler170.Rapid
#print axioms Ruler170.Rapid.Chart.bound
#print axioms Ruler170.Rapid.Chart.turned_ok
