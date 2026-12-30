module

public import Ruler170.RapidCells
public import Ruler170.RapidGrid

/-! Suficiencia del margen para las filas con cambios de polinomio.
En un nudo se comprueban tanto la traza izquierda como el valor derecho. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Control
open Enclose Jets

theorem next_bound {n : ℕ} {l r : ℤ} (s : Sheet) (h : l ≤ r)
    (er : (2:ℤ)^n ∣ r) (all : ∀ j ∈ s, (2:ℤ)^n ∣ j.1) :
    l ≤ after l r s ∧ after l r s ≤ r ∧ (2:ℤ)^n ∣ after l r s ∧
    ∀ j ∈ s, l < j.1 → after l r s ≤ j.1 := by
  induction s with
  | nil => simp [after,h,er]
  | cons j s ih =>
    obtain ⟨a,b,c,t⟩ := ih (fun i m ↦ all i (List.mem_cons_of_mem _ m))
    rw [after]
    split
    · next q =>
      refine ⟨le_min q.le a,(min_le_right _ _).trans b,?_,?_⟩
      · rcases min_choice j.1 (after l r s) with e|e
        · rw [e]
          exact all j List.mem_cons_self
        rwa [e]
      intro i m v
      rcases List.mem_cons.mp m with rfl|u
      · exact min_le_left _ _
      exact (min_le_right _ _).trans (t i u v)
    next q =>
      refine ⟨a,b,c,?_⟩
      intro i m v
      rcases List.mem_cons.mp m with rfl|u
      · contradiction
      exact t i u v

theorem active_length {d : ℕ} (k : ℤ) (s : Sheet)
    (h : ∀ j ∈ s, j.2.length ≤ d+1) : (active k s).length ≤ d+1 := by
  induction s with
  | nil => simp [active]
  | cons j s ih =>
    have H := ih fun i m ↦ h i (List.mem_cons_of_mem _ m)
    rw [active]
    split
    · rw [add_len]
      exact max_le (h j List.mem_cons_self) H
    exact H

theorem active_bound {s : Sheet} {k r l : ℤ} {M : ℝ} (lk : l ≤ k) (kr : k ≤ r)
    (a : k ≤ after k r s) (b : after k r s ≤ r)
    (nextK : ∀ j ∈ s, k < j.1 → after k r s ≤ j.1)
    (h : ∀ x ∈ Icc (l:ℝ) r, |lines s x| ≤ M) :
    ∀ x ∈ Icc (k:ℝ) (after k r s:ℝ), |Enclose.eval (active k s) x| ≤ M := by
  have K : (l:ℝ) ≤ k := by exact_mod_cast lk
  obtain e|e := a.eq_or_lt
  · rw [← e,Icc_self]
    rintro x hx
    rw [mem_singleton_iff.mp hx,active_ok s (x:=(k:ℝ)) (by simp)]
    exact h _ ⟨K,by exact_mod_cast kr⟩
  have E : (k:ℝ) < after k r s := by exact_mod_cast e
  have H : Ico (k:ℝ) (after k r s:ℝ) ⊆ {x | |Enclose.eval (active k s) x| ≤ M} := by
    intro x hx
    have H : ∀ j ∈ s, j.1 ≤ k ↔ (j.1:ℝ) ≤ x := by
      intro j m
      refine ⟨fun h ↦ le_trans (by exact_mod_cast h : (j.1:ℝ) ≤ k) hx.1,fun v ↦ ?_⟩
      by_contra! h
      have A : (after k r s:ℝ) ≤ j.1 := by exact_mod_cast nextK j m h
      exact hx.2.not_ge (A.trans v)
    change |Enclose.eval (active k s) x| ≤ M
    rw [active_ok s H]
    exact h x ⟨K.trans hx.1,hx.2.le.trans (by exact_mod_cast b)⟩
  have C := closure_minimal H (isClosed_le (eval_continuous _).abs continuous_const)
  rw [closure_Ico E.ne] at C
  exact fun _ hx ↦ C hx

theorem sufficient {f : Chart} {l r : ℤ} {e : ℚ} {n d : ℕ} {M u : ℝ}
    (al : (2:ℤ)^n ∣ l) (ar : (2:ℤ)^n ∣ r)
    (knots : ∀ j ∈ f.list, (2:ℤ)^n ∣ j.1)
    (len : ∀ j ∈ f.list, j.2.length ≤ d+1)
    (m : 0 < M) (small : 0 ≤ u) (big : u < 1)
    (ratio : 4*(d:ℝ)^2 ≤ u*2^n) (margin : M ≤ (1-u)*(e:ℝ))
    (bound : ∀ x ∈ Icc (l:ℝ) r, |f.val x| ≤ M) :
    f.bounded n l r e = true := by
  apply List.all_eq_true.mpr
  intro k hk
  split
  · next h =>
    have ax : (2:ℤ)^n ∣ k := by
      rcases List.mem_cons.mp hk with rfl|j
      · exact al
      obtain ⟨i,p,rfl⟩ := List.mem_map.mp j
      exact knots i p
    obtain ⟨a,b,c,t⟩ := next_bound _ h.2 ar knots
    apply fits_of_bound (active_length _ _ len) (dvd_sub c ax) a
      (mul_pos m f.positive) small big ratio (Z:=(e:ℝ)*f.den)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right margin f.positive.le
    · intro z hz
      apply Int.le_floor.mpr
      exact_mod_cast hz
    refine active_bound h.1 h.2 a b t ?_
    intro x hx
    have B := bound x hx
    rwa [Chart.val,abs_div,abs_of_pos f.positive,div_le_iff₀ f.positive] at B
  rfl

end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.sufficient
