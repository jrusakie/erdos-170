module

public import Ruler170.EncloseChain

/-!
# Selecting the unique active expression without expanding the jumps
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

namespace Chain

variable {i : ℕ} {us : List Panel} {u : Panel} {x : ℝ}

theorem contains (m : x ∈ domain u) : x ∈ hull u := by
  unfold domain at m
  split at m
  · exact m
  exact Ico_subset_Icc_self m

theorem packed (us : List Panel) (x : ℝ) :
    (curve us).val x = Curve.val (us.flatMap Panel.poly) x := by
  unfold curve Curve.val
  rw [List.map_reverse,List.sum_reverse]
  exact Curve.val_pack _ _

theorem off (h : chain i us = true) (m : x ∉ Icc (edge i) 1) :
    Curve.val (us.flatMap Panel.poly) x = 0 := by
  induction us generalizing i with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨rfl,a,b⟩ := cons h
    have H := edge_le.mpr (valid u a).le
    have G := edge_le.mpr (bounded b)
    rw [edge_end] at G
    have p : x ∉ domain u := fun e ↦ m ⟨(contains e).1,(contains e).2.trans G⟩
    rw [List.flatMap_cons,Curve.val_add,single u x a,indicator_of_notMem p,zero_add]
    exact ih b (fun e ↦ m ⟨H.trans e.1,e.2⟩)

theorem value (h : chain i us = true) (v : u ∈ us) (e : x ∈ domain u) :
    (curve us).val x = height u x := by
  rw [packed]
  induction us generalizing i with
  | nil => simp at v
  | cons y ys ih =>
    obtain ⟨rfl,a,b⟩ := cons h
    rw [List.flatMap_cons,Curve.val_add,single y x a]
    rcases List.mem_cons.mp v with rfl|v
    · rw [indicator_of_mem e,add_eq_left]
      by_cases W : u.r = B
      · cases ys with
        | nil => rfl
        | cons p ps =>
          have V := inside b (List.mem_cons_self (a := p))
          have K := valid p V.2.1
          exact (lt_irrefl _ (V.1.trans_lt (K.trans_le (V.2.2.trans_eq W.symm)))).elim
      rw [domain,ite_eq_right W] at e
      exact off b (fun f ↦ e.2.not_ge f.1)
    have V := inside b v
    have R : y.r < B := V.1.trans_lt ((valid u V.2.1).trans_le V.2.2)
    have p : x ∉ domain y := by
      rw [domain,ite_eq_right R.ne]
      exact fun q ↦ q.2.not_ge ((edge_le.mpr V.1).trans (contains e).1)
    rw [indicator_of_notMem p,zero_add]
    exact ih b v

theorem present (h : chain knot us = true) (a : x ∈ Icc b₀ 1) :
    ∃ u ∈ us, x ∈ hull u ∧ (curve us).val x = height u x := by
  rw [← knot_eq] at a
  obtain ⟨u,v,e⟩ := covers h (by decide +kernel : knot < B) a
  exact ⟨u,v,contains e,value h v e⟩

end Chain

end Ruler170.Enclose
#print axioms Ruler170.Enclose.Chain.present
