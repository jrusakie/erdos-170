module

public import Ruler170.TraceChosen
public import Ruler170.EncloseDifferential

/-! Dos combinaciones de las tablas originales sobre la misma partición y con un único denominador entero. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

/-- Numerador en coordenadas normalizadas, sin una segunda aplicación de scaled. -/
def blend (u v : ℤ) (p q : Panel) : Panel :=
  ⟨p.l,p.r,add (mul u (scaled p.z)) (mul v (scaled q.z))⟩

def same : List Panel → List Panel → Bool
  | [], [] => true
  | p::ps,q::qs => decide (p.l=q.l ∧ p.r=q.r) && same ps qs
  | _,_ => false

structure Table where
  rows : List Panel
  den : ℤ

def joined (f g : Data) (i j k : ℤ) : Table :=
  ⟨List.zipWith (blend (i*g.scale) (j*f.scale)) f.rows g.rows, k*f.denom*g.scale⟩

noncomputable section

def pieces (F : Panel → ℝ → ℝ) (us : List Panel) (x : ℝ) : ℝ :=
  (us.map fun p ↦ (domain p).indicator (F p) x).sum

theorem pieces_cons (F : Panel → ℝ → ℝ) (p : Panel) (us : List Panel) (x : ℝ) :
    pieces F (p::us) x = (domain p).indicator (F p) x + pieces F us x := by
  simp only [pieces,List.map_cons,List.sum_cons]

def poly (d : ℤ) (p : Panel) (x : ℝ) := eval p.z (arg p x) / d
def Table.val (t : Table) := pieces (poly t.den) t.rows

def rowVal (xs : List Panel) (x : ℝ) := (curve xs).val x

theorem row_cons {p : Panel} (v : p.valid = true) (us : List Panel) (x : ℝ) :
    rowVal (p::us) x = (domain p).indicator (height p) x + rowVal us x := by
  rw [rowVal,rowVal,Chain.packed,Chain.packed,List.flatMap_cons,Exact.Curve.val_add,
    Enclose.single p x v]

theorem combined {i : ℕ} {ps qs : List Panel} (p : chain i ps = true)
    (q : chain i qs = true) (h : same ps qs = true) (u v d : ℤ) (x : ℝ) :
    pieces (poly d) (List.zipWith (blend u v) ps qs) x =
      ((u:ℝ) * rowVal ps x + v * rowVal qs x) * D / d := by
  induction ps generalizing i qs with
  | nil =>
    cases qs with
    | nil =>
      change 0 = ((u:ℝ) * 0 + v * 0) * D / d
      ring
    | cons => simp [same] at h
  | cons a as ih =>
    cases qs with
    | nil => simp [same] at h
    | cons b bs =>
      obtain ⟨la,va,ca⟩ := Chain.cons p
      obtain ⟨lb,vb,cb⟩ := Chain.cons q
      simp only [same,Bool.and_eq_true,decide_eq_true_eq] at h
      have e : domain b = domain a := by rw [domain,domain,hull,hull,la,lb,h.1.2]
      have z : arg b x = arg a x := by rw [arg,arg,la,lb,h.1.2]
      have k := ih ca (h.1.2.symm ▸ cb) h.2
      rw [List.zipWith,pieces_cons,k,row_cons va,row_cons vb,e]
      change (domain a).indicator (poly d (blend u v a b)) x + _ = _
      by_cases m : x ∈ domain a
      · rw [indicator_of_mem m,indicator_of_mem m,indicator_of_mem m,poly,height,height,z]
        change eval (add (mul u (scaled a.z)) (mul v (scaled b.z))) (arg a x) / (d:ℝ) + _ = _
        rw [eval_add,eval_mul,eval_mul]
        have eD : (D:ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide +kernel)
        simp only [div_eq_mul_inv]
        field_simp
        ring
      rw [indicator_of_notMem m,indicator_of_notMem m,indicator_of_notMem m]
      ring

theorem joined_val {f g : Data} (p : f.valid = true) (q : g.valid = true)
    (h : same f.rows g.rows = true) (i j k : ℤ) (x : ℝ) :
    (joined f g i j k).val x = (i*f.val x+j*g.val x)/k := by
  rw [Table.val,joined]
  dsimp only
  rw [combined (Data.ok p) (Data.ok q) h,Data.val,Data.val,rowVal,rowVal,Data.denom]
  push_cast
  have P := Data.positive p
  have Q := Data.positive q
  have eD : (D:ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide +kernel)
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @joined_val
#print axioms joined_val
