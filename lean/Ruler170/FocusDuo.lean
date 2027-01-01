module

public import Ruler170.FocusGates

/-! Una sola cuenta para las dos medidas. Los importes se expresan
en las mismas unidades que los multiplicadores enteros de cada fila. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Steps
structure Pair where
  left : Steps
  right : Steps

namespace Pair

def one (w : Steps) : Pair := ⟨w,fixed 0⟩
def two (w : Steps) : Pair := ⟨fixed 0,w⟩
def both (p q : Pair) : Pair := ⟨p.left.join q.left,p.right.join q.right⟩
def zero : Pair := one (fixed 0)
def collect {α : Type} (f : α → Pair) (L : List α) :=
  L.foldr (fun a z ↦ (f a).both z) zero

end Pair

noncomputable section

def Duo (μ : Measure ℝ) (p : Pair) (v : ℝ) : Prop :=
  ∃ x y, Cash true μ p.left x ∧ Cash false (fold μ) p.right y ∧ x+y ≤ v

namespace Duo

variable {μ : Measure ℝ} {a b : Pair} {s t : ℝ} {w : Steps}

theorem relax (h : Duo μ a s) (e : s ≤ t) : Duo μ a t := by
  obtain ⟨x,y,u,v,p⟩ := h
  exact ⟨x,y,u,v,p.trans e⟩

theorem both (h : Duo μ a s) (k : Duo μ b t) : Duo μ (a.both b) (s+t) := by
  obtain ⟨x,y,u,v,p⟩ := h
  obtain ⟨z,l,w,g,q⟩ := k
  exact ⟨_,_,u.join w,v.join g,by linarith only [p,q]⟩

variable [IsFiniteMeasure μ]

theorem one (p : Cash true μ w s) : Duo μ (.one w) s :=
  ⟨_,_,p,Cash.fixed false (fold μ) 0,by simp⟩

theorem two (p : Cash false (fold μ) w s) : Duo μ (.two w) s :=
  ⟨_,_,Cash.fixed true μ 0,p,by simp⟩

theorem zero : Duo μ .zero 0 := by
  apply one
  simpa using Cash.fixed true μ 0

theorem collect {α : Type} {L : List α} {F : α → Pair} {V : α → ℝ}
    (h : ∀ a ∈ L, Duo μ (F a) (V a)) : Duo μ (Pair.collect F L) (L.map V).sum := by
  induction L with
  | nil => exact zero
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).both (ih (fun u c ↦ h u (List.mem_cons_of_mem _ c)))

end Duo

end

inductive Win where
  | low (i : ℕ)
  | up (i j : ℕ)
  | tail (i : ℕ)
  deriving DecidableEq

namespace Win

def valid : Win → Bool
  | low _ => true
  | up i j => decide (i ≤ j)
  | tail i => decide (i ≤ 4000)

def code : Win → ℤ → Pair
  | low i,z => .one (prefixCode i z)
  | up i j,z => .one (interval i j (-z))
  | tail i,z => .two (interval i 4000 (-z))

noncomputable section

def value (μ : Measure ℝ) : Win → ℝ
  | low i => μ.real (prefixSet true i)
  | up i j => -μ.real (strip true i j)
  | tail i => -(fold μ).real (strip false i 4000)

theorem read (μ : Measure ℝ) [IsFiniteMeasure μ] {a : Win} (h : a.valid = true) (z : ℤ) :
    Duo μ (a.code z) (value μ a*z) := by
  cases a with
  | low i => exact Duo.one (Cash.prefixPay true μ i z)
  | up i j =>
    apply Duo.one
    simpa only [Pair.one,code,value,Int.cast_neg,mul_neg,neg_mul] using
      Cash.intervalPay true μ (show i ≤ j from of_decide_eq_true h) (-z)
  | tail i =>
    apply Duo.two
    simpa only [Pair.two,code,value,Int.cast_neg,mul_neg,neg_mul] using
      Cash.intervalPay false (fold μ) (show i ≤ 4000 from of_decide_eq_true h) (-z)

end
end Win
end Ruler170.Focus
open Ruler170.Focus
#print axioms Win.read
#print axioms Duo.collect
