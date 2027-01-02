module

public import Ruler170.FourierSecant

/-! Coste de las secantes para la misma medida y su exceso plegado. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Secants
open Spline

structure Quote where
  r : Rect
  w : ℕ
  ceil : ℤ

def Quote.C (q : Quote) : ℤ := 10000*q.w
def Quote.X (q : Quote) : ℤ := -(q.w:ℤ)*q.r.x
def Quote.Y (q : Quote) : ℤ := -(q.w:ℤ)*q.r.y
def Quote.cap (q : Quote) : ℤ := 10000*q.ceil - q.w*q.r.z

def Quote.A (q : Quote) := planarCode library.read q.r.k q.X q.Y
def Quote.B (q : Quote) := axisCode library.read q.r.k q.C

def Quote.test (H : List Rect) (q : Quote) :=
  decide (q.r ∈ H ∧ 2 ≤ q.r.k ∧ q.r.k ≤ 40) && boxCheck q.r.k (-q.C) q.ceil

def primary : List Quote → Track
  | [] => nilTrack
  | q::qs => q.A.add (primary qs)
def secondary : List Quote → Track
  | [] => nilTrack
  | q::qs => q.B.add (secondary qs)
def price : List Quote → ℤ
  | [] => 0
  | q::qs => q.cap + price qs

def Holds (μ : Measure ℝ) (H : List Rect) : Prop := ∀ r ∈ H, r.Holds μ

variable {μ : Measure ℝ} {H : List Rect}

theorem cons {r : Rect} (a : r.Holds μ) (b : Holds μ H) : Holds μ (r::H) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|e
  · exact a
  exact b t e

variable [IsFiniteMeasure μ] (hf : Feasible μ) (u : Holds μ H)
include hf u

theorem Quote.paid (q : Quote) (ok : q.test H = true) :
    Twin μ q.A q.B ((q.cap:ℝ)/10000) := by
  rw [Quote.test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨a,l,h⟩,z⟩ := ok
  have b := box_upper l h (C := -q.C) (U := q.ceil) (of_decide_eq_true z)
  have f := mul_le_mul_of_nonneg_left (Rect.bound hf (u _ a)) (Nat.cast_nonneg (α := ℝ) q.w)
  refine ⟨vector (angle q.r.k) q.X q.Y, (q.C:ℝ) • Trees.wave (angle q.r.k),
    planar_under shared h _ _,axis_under shared h _,?_⟩
  rw [vector_eval,map_smul,smul_eq_mul,wave_eval,cap,X,Y]
  unfold C at b ⊢
  push_cast at b ⊢
  linarith only [b,f]

theorem paid {L : List Quote} (h : L.all (Quote.test H) = true) :
    Twin μ (primary L) (secondary L) ((price L:ℝ)/10000) := by
  induction L with
  | nil => simpa [primary,secondary,price] using (Twin.zero (μ := μ))
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [primary,secondary,price,Int.cast_add,add_div]
    exact (q.paid hf u h.1).add (ih h.2)

end Secants
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Secants
#check @paid
#print axioms Quote.paid
#print axioms paid
