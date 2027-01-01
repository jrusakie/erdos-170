module

public import Ruler170.LaplaceColumn

/-!
# Shared tables for the left and right transforms and their product
-/

@[expose] public section
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches.Trees.Turn

structure Trace where
  lx : ℤ
  ly : ℤ
  rx : ℤ
  ry : ℤ
  sx : ℤ
  sy : ℤ
  last : Gaussian
  deriving DecidableEq

def trace (b : Gaussian) : Trace :=
  ⟨(xword b id).val,(yword b id).val,
    (xword b (fun j ↦ 200-j)).val,(yword b (fun j ↦ 200-j)).val,
    (xword b (fun j ↦ 200+j)).val,(yword b (fun j ↦ 200+j)).val,ray b 200⟩

def slab (x : ℤ) : Word := ⟨x,2*(Gaussian.unit:ℤ)⟩

def Trace.Valid (T : Trace) (b : Gaussian) : Prop :=
  (slab T.lx).Rep (fun j ↦ (ray b j).x) ∧ (slab T.ly).Rep (fun j ↦ (ray b j).y) ∧
  (slab T.rx).Rep (fun j ↦ (ray b (200-j)).x) ∧ (slab T.ry).Rep (fun j ↦ (ray b (200-j)).y) ∧
  (slab T.sx).Rep (fun j ↦ (ray b (200+j)).x) ∧ (slab T.sy).Rep (fun j ↦ (ray b (200+j)).y) ∧
  T.last = ray b 200

theorem valid {b : Gaussian} {T : Trace} (hb : Allowed b) (h : T = trace b) : T.Valid b := by
  subst T
  have p := word_rep hb (f := id) (by intro j hj; exact le_trans hj.le (by decide))
  have q := word_rep hb (f := fun j ↦ 200-j) (by intros; omega)
  have w := word_rep hb (f := fun j ↦ 200+j) (by intros; omega)
  exact ⟨p.1,p.2,q.1,q.2,w.1,w.2,rfl⟩

end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#print axioms valid
