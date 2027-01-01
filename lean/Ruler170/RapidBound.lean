module

public import Ruler170.RapidSheets

/-! Cotas sobre intervalos enteros mediante traslación exacta y bisección limitada. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

def radius (h : ℤ) : Row → ℤ
  | [] => 0
  | c::p => |c| + h*radius h p

theorem radius_ok (p : Row) {h : ℤ} {x : ℝ} (a : |x| ≤ h) :
    |eval p x| ≤ (radius h p : ℝ) := by
  induction p with
  | nil => simp [eval,radius]
  | cons c p ih =>
    rw [eval,radius,Int.cast_add,Int.cast_abs,Int.cast_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul a ih (abs_nonneg _) ((abs_nonneg _).trans a))

def fits (p : Row) (z : ℤ) : ℕ → ℤ → ℤ → Bool
  | 0,l,r => decide (radius (r-l) (translate l p) ≤ z)
  | n+1,l,r =>
    if radius (r-l) (translate l p) ≤ z then true else
      let m := (l+r)/2
      fits p z n l m && fits p z n m r

theorem basic (p : Row) {l r z : ℤ} {x : ℝ} (h : radius (r-l) (translate l p) ≤ z)
    (u : x ∈ Icc (l:ℝ) r) : |eval p x| ≤ z := by
  have H : |x-l| ≤ ((r-l:ℤ):ℝ) := by
    rw [Int.cast_sub,abs_of_nonneg (sub_nonneg.mpr u.1)]
    exact sub_le_sub u.2 le_rfl
  have q := radius_ok (translate l p) H
  rw [translate_ok,add_sub_cancel] at q
  exact q.trans (by exact_mod_cast h)

theorem fits_ok {p : Row} {n : ℕ} {l r z : ℤ} {x : ℝ}
    (h : fits p z n l r = true) (u : x ∈ Icc (l:ℝ) r) : |eval p x| ≤ z := by
  induction n generalizing l r with
  | zero => rw [fits,decide_eq_true_eq] at h; exact basic p h u
  | succ n ih =>
    rw [fits] at h
    split at h
    · next q => exact basic p q u
    simp only [Bool.and_eq_true] at h
    rcases le_total x (((l+r)/2:ℤ):ℝ) with a|a
    · exact ih h.1 ⟨u.1,a⟩
    exact ih h.2 ⟨a,u.2⟩

def active (k : ℤ) : Sheet → Row
  | [] => []
  | j::u => if j.1 ≤ k then add j.2 (active k u) else active k u

def after (k r : ℤ) : Sheet → ℤ
  | [] => r
  | j::u => if k < j.1 then min j.1 (after k r u) else after k r u

theorem active_ok {k : ℤ} {x : ℝ} (u : Sheet)
    (e : ∀ j ∈ u, j.1 ≤ k ↔ (j.1:ℝ) ≤ x) :
    eval (active k u) x = lines u x := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    have H := ih fun i m ↦ e i (List.mem_cons_of_mem _ m)
    by_cases hr : j.1 ≤ k
    · simp [active,lines_cons,ray,hr,(e j List.mem_cons_self).mp hr,eval_add,H]
    simp [active,lines_cons,ray,hr,mt (e j List.mem_cons_self).mpr hr,H]

theorem after_ok {k r : ℤ} {x : ℝ} (v : x ≤ r) (u : Sheet)
    (e : ∀ j ∈ u, j.1 ≤ k ↔ (j.1:ℝ) ≤ x) :
    x ≤ (after k r u : ℝ) := by
  induction u with
  | nil => exact v
  | cons j u ih =>
    have H := ih fun i m ↦ e i (List.mem_cons_of_mem _ m)
    rw [after]
    split
    · next h =>
      rw [Int.cast_min,le_min_iff]
      exact ⟨(lt_of_not_ge (fun a ↦ h.not_ge ((e j List.mem_cons_self).mpr a))).le,H⟩
    exact H

theorem latest {l : ℤ} {x : ℝ} (a : (l:ℝ) ≤ x) (u : Sheet) :
    ∃ k ∈ l::u.map Prod.fst, l ≤ k ∧ (k:ℝ) ≤ x ∧
      ∀ j ∈ u, j.1 ≤ k ↔ (j.1:ℝ) ≤ x := by
  classical
  let A := (l::u.map Prod.fst).toFinset.filter (fun k : ℤ ↦ (k:ℝ) ≤ x)
  have L : l ∈ A := Finset.mem_filter.mpr ⟨by simp,a⟩
  let k := A.max' ⟨l,L⟩
  have m := Finset.mem_filter.mp (A.max'_mem ⟨l,L⟩)
  refine ⟨k,List.mem_toFinset.mp m.1,Finset.le_max' _ _ L,m.2,?_⟩
  intro j hj
  refine ⟨fun h ↦ le_trans (by exact_mod_cast h : (j.1:ℝ) ≤ k) m.2,fun b ↦ ?_⟩
  have p : j.1 ∈ A := Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,hj,rfl⟩)),b⟩
  exact Finset.le_max' _ _ p

def inspect (n : ℕ) (u : Sheet) (l r z : ℤ) : Bool :=
  (l::u.map Prod.fst).all fun k ↦
    if l ≤ k ∧ k ≤ r then fits (active k u) z n k (after k r u) else true

theorem inspect_ok {n : ℕ} {u : Sheet} {l r z : ℤ} {x : ℝ}
    (h : inspect n u l r z = true) (v : x ∈ Icc (l:ℝ) r) : |lines u x| ≤ (z:ℝ) := by
  obtain ⟨k,m,ll,hh,e⟩ := latest v.1 u
  have H := List.all_eq_true.mp h k m
  have hr : k ≤ r := by exact_mod_cast hh.trans v.2
  rw [ite_eq_left (And.intro ll hr)] at H
  rw [← active_ok u e]
  exact fits_ok H ⟨hh,after_ok v.2 u e⟩

end Ruler170.Rapid
#print axioms Ruler170.Rapid.inspect_ok
