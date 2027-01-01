module

public import Ruler170.SplineShift

/-! Minorantes en las dos ventanas de longitud k/200 para medidas con átomos. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

namespace Fine

/-- El mismo tipo de dato que en la malla de 40. Las unidades y el
    comprobador son específicos de la nueva malla. -/
def valid (e : Gate) : Bool :=
  decide (0 < e.k ∧ e.k < 200 ∧ 50*e.bid^2 ≤ e.k*e.u*e.v)

def last (k v : ℕ) : Panel := fun p ↦
  let w := -((S:ℤ)*v)
  (Word.const w).sub (.scale w (.below (200-k+p)))

def panel (e : Gate) := plus (stepCode e.k (-(e.u:ℤ))) (last e.k e.v)

def pages (G : List Gate) : Panel :=
  G.foldr (fun e p ↦ plus (panel e) p) (flatPanel (.const 0))

def price (G : List Gate) : ℕ := (G.map Gate.bid).sum

noncomputable section

/-- En el nudo 1-k/200 se paga incluso la traza negativa. En ese nudo
    la ventana abierta real vale cero, así que la dirección es segura. -/
theorem last_minor (k v : ℕ) :
    Minor (last k v) (fun x ↦ -(v:ℝ)*(right (tick k)).val x) := by
  apply Minor.of_steps (l := fun p j ↦ if j < 200-k+p then 0 else -((S:ℤ)*v))
    (fun p ↦ Word.rep_final _ _)
  intro x j h p
  simp only [add_lt_add_iff_right,right,window,Set.indicator]
  by_cases e : x ∈ Ioc (1-tick k) 1
  · rw [ite_eq_left e]
    have d : 200 < (j+1:ℕ)+k := by
      have u : x ≤ ((j+1:ℕ):ℝ)/200 := h.range.2
      have z : 1 - (k:ℝ)/200 < x := e.1
      exact_mod_cast (show (200:ℝ) < ((j+1:ℕ):ℝ)+k by linarith only [u,z])
    rw [ite_eq_right (show ¬j < 200-k by omega)]
    simp
  rw [ite_eq_right e]
  split <;> simp
  positivity

def bill (e : Gate) : Test :=
  (-(e.u:ℝ)) • left (tick e.k) + (-(e.v:ℝ)) • right (tick e.k)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)

theorem panel_minor {e : Gate} (h : valid e = true) :
    Minor (panel e) (bill e).val := by
  obtain ⟨_,u,_⟩ := of_decide_eq_true h
  have g := (step_minor u (-(e.u:ℤ))).add (last_minor e.k e.v)
  rw [Int.cast_neg,Int.cast_natCast] at g
  exact g

include hf

theorem pay {e : Gate} (h : valid e = true) :
    action μ (bill e) ≤ -(e.bid:ℝ) := by
  obtain ⟨p,q,z⟩ := of_decide_eq_true h
  have r : 50*(e.bid:ℝ)^2 ≤ (e.k:ℝ)*e.u*e.v := by exact_mod_cast z
  have t : tick e.k ≤ 1 := by
    have a : (e.k:ℝ) < 200 := by exact_mod_cast q
    unfold tick
    linarith only [a]
  have u := ends_weighted hf (by unfold tick; positivity) t
    (by positivity : 0 ≤ (e.u:ℝ)) (by positivity : 0 ≤ (e.v:ℝ))
  have b : (e.bid:ℝ)/2 ≤ √((e.u:ℝ)*e.v*tick e.k) := by
    apply le_sqrt_of_sq_le
    unfold tick
    linarith only [r]
  rw [bill,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,left_eval,right_eval]
  linarith only [u,b]

theorem paid {G : List Gate} (h : G.all valid = true) :
    ∃ f : Test, Minor (pages G) f.val ∧ action μ f ≤ -(price G:ℝ) := by
  induction G with
  | nil =>
    refine ⟨0,Minor.zero,?_⟩
    simp [price]
  | cons e G ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨f,s,t⟩ := ih h.2
    refine ⟨bill e + f,(panel_minor h.1).add s,?_⟩
    rw [map_add,show price (e::G) = e.bid + price G by simp [price],Nat.cast_add,neg_add]
    exact add_le_add (pay hf h.1) t

theorem charge {G : List Gate} (h : G.all valid = true) :
    Twin μ (.line (pages G)) nilTrack (-(price G:ℝ)) := by
  obtain ⟨f,s,t⟩ := paid hf h
  exact Twin.on_left (f := f) (Track.linear s) t

end
end Fine
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @Fine.charge
#print axioms Fine.last_minor
#print axioms Fine.pay
#print axioms Fine.charge
