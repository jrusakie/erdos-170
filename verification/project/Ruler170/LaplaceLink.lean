module

public import Ruler170.LaplaceTariffPQ

/-! Acoplamiento de las columnas de Laplace para las dos medidas. -/

@[expose] public section
open Real MeasureTheory Measure Filter Set

namespace Ruler170.Harmonic.Laplace
open SparseRulers Ruler170.Branches.Trees.RootArc

namespace Coupling

open Ruler170.Borel Ruler170.Branches.Trees.Turn Spline

def Link.A (f : Link) : Track :=
  dampCode f.pole.loc f.pole.data.rx f.pole.data.ry f.lhs.x f.lhs.y

def Link.B (f : Link) : Track :=
  (dampCode f.pole.loc f.pole.data.rx f.pole.data.ry (-f.vec.x) (-f.vec.y)).add
    (dampCode f.pole.loc f.pole.data.sx f.pole.data.sy (-f.vec.x) (-f.vec.y))

def permitted (H : List Support) (L : List Link) := L.all fun f ↦ decide (f.src ∈ H)

def first : List Link → Track
  | [] => nilTrack
  | f :: fs => f.A.add (first fs)

def second : List Link → Track
  | [] => nilTrack
  | f :: fs => f.B.add (second fs)

def total : List Link → ℤ
  | [] => 0
  | f :: fs => f.cost + total fs

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {H : List Support}
  (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

def Ready (μ : Measure ℝ) (H : List Support) : Prop := ∀ p ∈ H, p.Holds μ

omit [IsFiniteMeasure μ] in
theorem Ready.cons {p : Support} (a : p.Holds μ) (b : Ready μ H) : Ready μ (p::H) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|e
  · exact a
  exact b t e

include hf hc

theorem Link.paid (f : Link) (h : f.src.Holds μ) :
    Twin μ f.A f.B ((f.cost:ℝ)/10000) := by
  have s : f.pole.Sound := f.src.j.sound
  refine ⟨_,
    view (↑(-f.vec.x):ℝ) (↑(-f.vec.y):ℝ) f.pole.s
      (continuous_const.sub continuous_id : Continuous (fun x : ℝ ↦ 1-x)) +
    view (↑(-f.vec.x):ℝ) (↑(-f.vec.y):ℝ) f.pole.s
      (continuous_const.add continuous_id : Continuous (fun x : ℝ ↦ 1+x)),
    reverse_under s.allowed s.trace_ok f.lhs.x f.lhs.y,
    (reverse_under s.allowed s.trace_ok (-f.vec.x) (-f.vec.y)).add
      (forward_under s.allowed s.trace_ok (-f.vec.x) (-f.vec.y)),?_⟩
  rw [view_Q (mem_ae_iff.mpr hf.1),folded_plane hf s.nz]
  push_cast
  exact f.fee hf hc h

theorem Ready.pay (a : Ready μ H) {L : List Link} (h : permitted H L = true) :
    Twin μ (first L) (second L) ((total L:ℝ)/10000) := by
  induction L with
  | nil => simpa [first,second,total] using (Twin.zero (μ := μ))
  | cons f fs ih =>
    rw [permitted,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [first,second,total,Int.cast_add,add_div]
    exact (f.paid hf hc (a _ h.1)).add (ih h.2)

end Coupling
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Coupling
#check @Ready.pay
#print axioms Link.paid
#print axioms Ready.pay
