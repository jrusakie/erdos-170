module

public import Ruler170.FocusDuo

/-! Las tres clases de sumandos de extremo y sus premisas explícitas.
Un límite de masa abierta sólo sirve a través de una ventana ya demostrada. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
abbrev Ledger := Win → ℤ

def Holds (μ : Measure ℝ) (s : Ledger) := ∀ a, (s a:ℝ) ≤ (C:ℝ)*Win.value μ a

theorem cpos : (0:ℝ) < C := by norm_num [C]

inductive Item where
  | use (w : Win) (x : ℕ)
  | ends (k x y d : ℕ)
  | cone (b : Bool) (k i j x y s B : ℕ)

namespace Item

def code : Item → Pair
  | use w x => w.code (-(x:ℤ))
  | ends k x y _ => .one (gate k x y)
  | cone b k i j x y _ _ => .one (wedge b k i j x y)

def price (l : Ledger) : Item → ℤ
  | use w x => l w * (x:ℤ)
  | ends _ _ _ d => (C:ℤ)*d
  | cone .. => 0

def check (l : Ledger) : Item → Bool
  | use w _ => w.valid
  | ends k x y d => decide (0 < k ∧ k ≤ 4000 ∧ 1000*d^2 ≤ x*y*k)
  | cone _ k i j x y s B =>
    decide (0 < k ∧ i < j ∧ k+j ≤ 4000 ∧ s+k+j ≤ 4000 ∧ -(B:ℤ) ≤ l (.tail s) ∧
      0 < x ∧ y*(C*(k+j-i)+2000*B) ≤ x*C*k)

def credit (l : Ledger) (L : List Item) := (L.map (price l)).sum

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {l : Ledger}

theorem paid (hf : Feasible μ) (k : Holds μ l) {u : Item} (h : check l u = true) :
    Duo μ u.code (-(price l u:ℝ)/C) := by
  cases u with
  | use w x =>
    apply (Win.read μ (a := w) h (-(x:ℤ))).relax
    rw [le_div_iff₀ cpos,price]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (k w) (Nat.cast_nonneg x)]
  | ends d x y z =>
    rw [check,decide_eq_true_eq] at h
    apply (Duo.one (gate_pay hf h.1 h.2.1 h.2.2)).relax
    rw [le_div_iff₀ cpos,price]
    push_cast
    exact le_of_eq (by ring)
  | cone b d i j x y s B =>
    rw [check,decide_eq_true_eq] at h
    obtain ⟨a,g,r,t,q,dx,m⟩ := h
    have H := k (.tail s)
    have z : -(B:ℝ) ≤ (l (.tail s):ℝ) := by exact_mod_cast q
    rw [Win.value] at H
    have f : (C:ℝ)*(fold μ).real (strip false s 4000) ≤ B := by linarith only [z,H]
    simpa only [price,Int.cast_zero,neg_zero,zero_div,code] using
      Duo.one (wedge_pay hf b a g r t f dx m)

theorem collected (hf : Feasible μ) (k : Holds μ l) {L : List Item}
    (h : L.all (check l) = true) : Duo μ (Pair.collect code L) (-(credit l L:ℝ)/C) := by
  induction L with
  | nil =>
    simp only [credit,List.map_nil,List.sum_nil,Int.cast_zero,neg_zero,zero_div]
    exact Duo.zero
  | cons a t ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    apply ((paid hf k h.1).both (ih h.2)).relax
    simp only [credit,List.map_cons,List.sum_cons,Int.cast_add]
    exact le_of_eq (by ring)

end Item
end Ruler170.Focus
open Ruler170.Focus
#check @Item.collected
#print axioms Item.collected
