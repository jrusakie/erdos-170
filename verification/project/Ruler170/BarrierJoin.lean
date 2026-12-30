module

public import Ruler170.BarrierIntegral

/-!
# Telescoping the differential majorant across every junction
-/

@[expose] public section
open Real MeasureTheory Set
open scoped Interval
noncomputable section

namespace Ruler170.Barrier
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

theorem price_mono (b x : ℝ) : Monotone (price b x) :=
  fun _ _ e ↦ mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by exact_mod_cast e) scale_pos.le) (exp_pos _).le

namespace Controlled
variable {b : ℝ} {r : ℤ} {f : ℝ → ℝ} (H : Controlled b r f)
include H

theorem join {x y z : ℝ} (l : b₀ ≤ x) (p : x ≤ y) (q : y ≤ z) (u : z ≤ 1) :
    (∫ t in x..z, f t) = (∫ t in x..y, f t) + ∫ t in y..z, f t :=
  (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le p).mpr
      (H.integrable.mono_set (Icc_subset_Icc l (q.trans u))))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le q).mpr
      (H.integrable.mono_set (Icc_subset_Icc (l.trans p) u)))).symm

theorem part_sum {u v : Panel} (m : u ∈ forward.rows) (n : v ∈ slope.rows)
    (l : u.l = v.l) (a : u.r = v.r) {i c out : ℤ} (hi : -unit ≤ i)
    {ps : List Part} (h : pieces u v r out i c ps = true) :
    (∫ t in point u i..edge u.r, f t) ≤ price b (edge u.r) out - price b (point u i) c := by
  induction ps generalizing i c with
  | nil =>
    simp only [pieces,decide_eq_true_eq] at h
    rw [h.1,point_right,intervalIntegral.integral_same]
    exact sub_nonneg.mpr (price_mono _ _ h.2)
  | cons p ps ih =>
    obtain ⟨⟨ij,ju,tr⟩,ok,more⟩ := pieces_cons h
    have I := H.integral m n l a hi ij ju tr ok
    have J := ih (hi.trans ij) more
    have v0 := (Chain.inside (Data.ok forward_ok) m).2.1
    have L := edge_lt.mpr (valid u v0)
    have E := (region m ⟨le_rfl,L.le⟩).1
    have R := (region m ⟨L.le,le_rfl⟩).2
    rw [H.join (E.trans ((point_left u).symm.le.trans (point_mono v0 hi)))
      (point_mono v0 ij) ((point_mono v0 ju).trans_eq (point_right u)) R]
    linarith only [I,J]

theorem panel_sum {i : ℕ} {us vs : List Panel} {rows : List (List Part)} {c : ℤ}
    (chain_ok : chain i us = true) (m : ∀ u ∈ us, u ∈ forward.rows)
    (n : ∀ v ∈ vs, v ∈ slope.rows) (test : scan r c us vs rows = true) :
    (∫ t in edge i..1, f t) ≤ -price b (edge i) c := by
  induction us generalizing i vs rows c with
  | nil =>
    cases vs <;> cases rows <;> simp [scan] at test
    have E : i = B := of_decide_eq_true chain_ok
    rw [E,edge_end,intervalIntegral.integral_same]
    have C := price_mono b 1 test
    exact neg_nonneg.mpr (C.trans_eq (by simp [price]))
  | cons u us ih =>
    cases vs with
    | nil => simp [scan] at test
    | cons v vs =>
      cases rows with
      | nil => simp [scan] at test
      | cons ps qs =>
        obtain ⟨rfl,U,K⟩ := Chain.cons chain_ok
        obtain ⟨⟨l,a⟩,p,s⟩ := scan_cons test
        have F := m u List.mem_cons_self
        have I := H.part_sum F (n v List.mem_cons_self) l a le_rfl p
        rw [point_left] at I
        have J := ih K (fun t ht ↦ m t (List.mem_cons_of_mem u ht))
          (fun t ht ↦ n t (List.mem_cons_of_mem v ht)) s
        have L := (edge_lt.mpr (valid u U)).le
        rw [H.join (region F ⟨le_rfl,L⟩).1 L (region F ⟨L,le_rfl⟩).2 le_rfl]
        linarith only [I,J]

theorem cost {rows : List (List Part)} (ok : accepted r rows = true) :
    (∫ t in Icc b₀ 1, f t) ≤ factor b b₀ * 0.88277968 := by
  have E := H.panel_sum (Data.ok forward_ok) (fun _ m ↦ m) (fun _ m ↦ m) ok
  rw [knot_eq,price] at E
  have K : (initial:ℝ)/scale = -0.88277968 := by norm_num [initial,scale]
  rw [K,mul_neg,neg_neg] at E
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num [b₀])]
  exact E

end Controlled
end Ruler170.Barrier
open Ruler170.Barrier
#check @Controlled.cost
#print axioms Controlled.part_sum
#print axioms Controlled.panel_sum
#print axioms Controlled.cost
