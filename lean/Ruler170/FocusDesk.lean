module

public import Ruler170.FocusShell

/-! Una caja con cotas de masas conocidas. Cada cierre de bloque guarda
sólo los datos que tienen que seguir estando disponibles. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

def freeZone : Zone := ⟨0,2*R,⟨0,0⟩,⟨0,0⟩⟩

theorem Sized.free {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Sized μ) (k : ℕ) :
    freeZone.Inside ((col k).view μ) := by
  have E : μ.real univ ≤ 2 := by
    have e := h.main.2
    norm_num [R,C,principal] at e
    linarith only [e]
  have F : ‖(col k).view μ‖ ≤ 2 := by
    rw [Col.view]
    refine (norm_integral_le_integral_norm _).trans ?_
    have a (x : ℝ) : ‖(col k).tone x‖ = 1 := rot_norm _
    simpa only [a,integral_const,smul_eq_mul,mul_one] using
      (show (∫ _ : ℝ, (1:ℝ) ∂μ) ≤ 2 by simpa using E)
  unfold Zone.Inside freeZone
  simp only [Int.cast_zero,Int.cast_mul,Int.cast_ofNat,Vec.det,zero_mul,sub_zero]
  exact ⟨mul_nonneg rpos.le (norm_nonneg _),by linarith only [mul_le_mul_of_nonneg_left F rpos.le],
    le_rfl,le_rfl⟩

theorem Sized.baseline {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Sized μ) (w : Win) :
    ((-2*R:ℤ):ℝ) ≤ (C:ℝ)*Win.value μ w := by
  have u := h.main.2
  have f := h.side.2
  have t := cpos
  rw [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,R,Int.cast_natCast]
  rw [R,Int.cast_natCast] at u f
  cases w with
  | low k =>
    rw [Win.value]
    exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) t.le).trans (mul_nonneg t.le measureReal_nonneg)
  | up i j =>
    have e := mul_le_mul_of_nonneg_right
      (measureReal_mono (μ := μ) (subset_univ (strip true i j))) t.le
    rw [Win.value]
    norm_num [principal,C] at u e ⊢
    linarith only [u,e]
  | tail i =>
    have e := mul_le_mul_of_nonneg_right
      (measureReal_mono (μ := fold μ) (subset_univ (strip false i 4000))) t.le
    rw [Win.value]
    norm_num [remainder,C] at f e ⊢
    linarith only [f,e]

structure Desk where
  A : Atlas
  l : Ledger

def Desk.TrueFor (μ : Measure ℝ) (s : Desk) : Prop := Valid μ s.A ∧ Holds μ s.l

structure Fact where
  w : Win
  value : ℤ

def books : List Fact → Ledger
  | [] => fun _ ↦ -2*R
  | a::t => fun w ↦ if w = a.w then a.value else books t w

structure Page where
  entries : ℕ → Zone
  notes : List Fact

def Page.desk (p : Page) : Desk :=
  ⟨fun i ↦ if i < 81 then p.entries i else freeZone, books p.notes⟩

def same (p q : Zone) := decide (p.l = q.l ∧ p.h = q.h ∧ p.p = q.p ∧ p.q = q.q)

def Page.matches (p : Page) (s : Desk) :=
  (List.range 81).all (fun i ↦ same (s.A i) (p.entries i)) &&
    p.notes.all (fun a ↦ decide (a.value ≤ s.l a.w))

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Desk} {p : Page}

theorem books_hold (h : Sized μ) {l : Ledger} (v : Holds μ l) {L : List Fact}
    (b : L.all (fun a ↦ decide (a.value ≤ l a.w)) = true) : Holds μ (books L) := by
  induction L with
  | nil => exact h.baseline
  | cons a t ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at b
    intro w
    simp only [books]
    split
    next e =>
      subst w
      exact le_trans (by exact_mod_cast b.1 : (a.value:ℝ) ≤ l a.w) (v _)
    exact ih b.2 w

theorem Page.keep (h : Sized μ) (u : s.TrueFor μ) (k : p.matches s = true) :
    p.desk.TrueFor μ := by
  rw [Page.matches,Bool.and_eq_true,List.all_eq_true] at k
  refine ⟨?_,books_hold h u.2 k.2⟩
  intro i
  change (if i < 81 then p.entries i else freeZone).Inside _
  split
  next b =>
    have e := k.1 i (List.mem_range.mpr b)
    rw [same,decide_eq_true_eq] at e
    have g := u.1 i
    unfold Zone.Inside at g
    rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at g
    exact g
  exact h.free i

end Ruler170.Focus
open Ruler170.Focus
#print axioms Sized.free
#print axioms Page.keep
