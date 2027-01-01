module

public import Ruler170.FourierCone

/-! Conos a coste nulo sobre la malla, con sus dos trazas. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Secants
open Spline

structure Wing where
  t : ℕ
  u : ℕ
  v : ℕ
  p : ℕ
  q : ℕ

def Wing.ok (w : Wing) := decide
  (0 < w.t ∧ w.u < w.v ∧ w.t+w.v ≤ 60 ∧ 0 < w.q ∧
   w.p*(100*(w.t+w.v)+19) ≤ w.q*100*w.t + w.p*100*w.u)

def Wing.line (w : Wing) := plus
  (plus (stepCode w.v w.p) (stepCode w.u (-(w.p:ℤ)))) (stepCode w.t (-(w.q:ℤ)))

def wings : List Wing → Panel
  | [] => flatPanel (.const 0)
  | w::ws => plus w.line (wings ws)

noncomputable section

def Wing.f (w : Wing) : Test :=
  ((w.p:ℤ):ℝ) • left (tick w.v) + (↑(-(w.p:ℤ)):ℝ) • left (tick w.u) +
    (↑(-(w.q:ℤ)):ℝ) • left (tick w.t)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)

include hf hc

theorem Wing.paid {w : Wing} (e : w.ok = true) :
    Minor w.line w.f.val ∧ action μ w.f ≤ 0 := by
  obtain ⟨t,a,b,q,c⟩ := of_decide_eq_true e
  have p : 0 < (w.q:ℝ) := by exact_mod_cast q
  have eq : (w.p:ℝ)*(100*(w.t+w.v:ℝ)+19) ≤ w.q*100*w.t + (w.p:ℝ)*100*w.u :=
    by exact_mod_cast c
  have d := tapered (t := tick w.t) (u := tick w.u) (v := tick w.v) hf hc
    (by unfold tick; positivity) (by unfold tick; positivity)
    (div_lt_div_of_pos_right (by exact_mod_cast a) (by norm_num))
    (by unfold tick; linarith only [show (w.t:ℝ) + w.v ≤ 60 by exact_mod_cast b])
    (Nat.cast_nonneg w.p) p (by unfold tick; linarith only [eq])
  refine ⟨((step_minor (by omega : w.v < 200) w.p).add
    (step_minor (by omega : w.u < 200) (-(w.p:ℤ)))).add
    (step_minor (by omega : w.t < 200) (-(w.q:ℤ))),?_⟩
  simp only [f,map_add,map_smul,smul_eq_mul,left_eval,Int.cast_neg,Int.cast_natCast]
  linarith only [d]

theorem wing_sum {W : List Wing} (h : W.all Wing.ok = true) :
    ∃ f : Test, Minor (wings W) f.val ∧ action μ f ≤ 0 := by
  induction W with
  | nil => exact ⟨0,Minor.zero,by simp⟩
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨f,u,v⟩ := ih h.2
    obtain ⟨s,t⟩ := Wing.paid hf hc (w := w) h.1
    exact ⟨w.f+f,s.add u,by rw [map_add]; exact add_nonpos t v⟩

theorem free {W : List Wing} (h : W.all Wing.ok = true) :
    Twin μ (.line (wings W)) nilTrack 0 := by
  obtain ⟨f,p,q⟩ := wing_sum hf hc h
  exact Twin.on_left (f := f) (Track.linear p) q

end

end Secants
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Secants
#check @free
#print axioms Wing.paid
#print axioms free
