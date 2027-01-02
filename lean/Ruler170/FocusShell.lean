module

public import Ruler170.FocusCut

/-! Lectura de una cota radial mediante la identidad exacta de potencia.
El número entero propuesto es un radio en escala R, no su cuadrado. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

namespace Col

def inner (t : Col) (m d : ℤ) := decide (d^2 ≤ R*(m+t.refund (-R)))
def outer (t : Col) (m d : ℤ) := decide (0 ≤ d ∧ R*(-m-t.refund R) ≤ d^2)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {k : ℕ} {m d : ℤ}

theorem closer (hf : Feasible μ) (h : (m:ℝ) ≤ (R:ℝ)*(col k).shade μ)
    (e : (col k).inner m d = true) : (d:ℝ) ≤ (R:ℝ)*‖(col k).view μ‖ := by
  rw [inner,decide_eq_true_eq] at e
  have E : (d:ℝ)^2 ≤ (R:ℝ)*((m:ℝ)+(col k).refund (-R)) := by exact_mod_cast e
  have F := refund_le (col_ok k) (-R)
  rw [Int.cast_neg,neg_neg] at F
  apply le_of_sq_le_sq _ (mul_nonneg rpos.le (norm_nonneg _))
  rw [mul_pow,power_eq hf]
  linarith only [E,mul_le_mul_of_nonneg_left (add_le_add h F) rpos.le]

theorem farther (hf : Feasible μ) (h : (m:ℝ) ≤ -(R:ℝ)*(col k).shade μ)
    (e : (col k).outer m d = true) : (R:ℝ)*‖(col k).view μ‖ ≤ d := by
  rw [outer,decide_eq_true_eq] at e
  have E : (R:ℝ)*(-(m:ℝ)-(col k).refund R) ≤ (d:ℝ)^2 := by exact_mod_cast e.2
  have F := refund_le (col_ok k) R
  apply le_of_sq_le_sq _ (by exact_mod_cast e.1)
  rw [mul_pow,power_eq hf]
  linarith only [E,mul_le_mul_of_nonneg_left (add_le_add h F) rpos.le]

end Col

inductive News where
  | inner (k : ℕ) (d : ℤ)
  | outer (k : ℕ) (d : ℤ)
  | ray (k : ℕ) (v : Vec) (s : Slice)
  | entry (w : Win) (d : ℤ)
  | void

namespace News

def target : News → Claim
  | inner k _ => .shade k R
  | outer k _ => .shade k (-R)
  | ray k v _ => .beam k v
  | entry w _ => .win w
  | void => .zero

def accept (A : Atlas) (m : ℤ) : News → Bool
  | inner k d => (col k).inner m d
  | outer k d => (col k).outer m d
  | ray k v s => s.check (A k) v m
  | entry _ d => decide (d ≤ m)
  | void => decide (0 < m)

def write (A : Atlas) (i : ℕ) (w : Zone) : Atlas := fun k ↦ if k = i then w else A k

def zones (A : Atlas) : News → Atlas
  | inner k d => write A k {A k with l := d}
  | outer k d => write A k {A k with h := d}
  | ray k _ s => write A k (s.result (A k))
  | entry .. => A
  | void => write A 1 {A 1 with l := 1, h := 0}

def books (l : Ledger) : News → Ledger
  | entry w d => fun v ↦ if v = w then d else l v
  | _ => l

variable {μ : Measure ℝ} {k : ℕ} {A : Atlas} {l : Ledger} {w : Zone} {b : News} {m : ℤ}

theorem written (e : Valid μ A) (h : w.Inside ((col k).view μ)) : Valid μ (write A k w) := by
  intro j
  unfold write
  split
  next s => exact s.symm ▸ h
  exact e j

theorem learn [IsFiniteMeasure μ] (hf : Feasible μ) (u : Valid μ A) (v : Holds μ l)
    (h : (m:ℝ) ≤ b.target.value μ) (g : b.accept A m = true) :
    Valid μ (b.zones A) ∧ Holds μ (b.books l) := by
  cases b with
  | inner k d =>
    simp only [Claim.value,target,Claim.linear,Claim.cuts,Claim.adjust,add_zero] at h
    exact ⟨written u (w := {A k with l := d})
      ⟨Col.closer hf h g,(u k).2⟩,v⟩
  | outer k d =>
    simp only [Claim.value,target,Claim.linear,Claim.cuts,Claim.adjust,add_zero,Int.cast_neg] at h
    exact ⟨written u (w := {A k with h := d})
      ⟨(u k).1,Col.farther hf h g,(u k).2.2⟩,v⟩
  | ray k d s =>
    simp only [Claim.value,target,Claim.linear,Claim.cuts,Claim.adjust,add_zero] at h
    exact ⟨written u (Slice.sound (u k) h (s := s) g),v⟩
  | entry w d =>
    simp only [Claim.value,target,Claim.linear,Claim.cuts,Claim.adjust,add_zero,zero_add] at h
    rw [accept,decide_eq_true_eq] at g
    refine ⟨u,?_⟩
    intro z
    simp only [books]
    split
    next e =>
      subst z
      rw [mul_comm, R, Int.cast_natCast] at h
      exact le_trans (by exact_mod_cast g : (d:ℝ) ≤ m) h
    exact v z
  | void =>
    simp only [Claim.value,target,Claim.linear,Claim.cuts,Claim.adjust,add_zero] at h
    rw [accept,decide_eq_true_eq] at g
    exact ((show (0:ℝ) < m by exact_mod_cast g).not_ge h).elim

end News
end Ruler170.Focus
open Ruler170.Focus
#check @News.learn
#print axioms News.learn
