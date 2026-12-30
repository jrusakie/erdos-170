module

public import Ruler170.RapidScaling

/-! Exact conversion to the sheet accepted by the compact reader. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Construct
open Exact PolynomialTrial Enclose Control

def sheet (m M : ℕ) : Curve → Sheet
  | [] => []
  | j::f =>
    if j.cut.x < 1 then
      (knot m M j.cut.x, (entries j.p).map (scaled M)) :: sheet m M f
    else sheet m M f

def chart (m M : ℕ) (f : Curve) : Chart :=
  fromRows (width m M) m M (sheet m M f)

theorem denominators_append {u v : List ℚ} {M : ℕ} :
    (∀ a ∈ u ++ v, a.den ∣ M) ↔ (∀ a ∈ u, a.den ∣ M) ∧ (∀ a ∈ v, a.den ∣ M) := by
  constructor
  · intro h
    exact ⟨fun a ha ↦ h a (List.mem_append_left _ ha),fun a ha ↦ h a (List.mem_append_right _ ha)⟩
  rintro ⟨hu,hv⟩ a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)

theorem sheet_length (m M : ℕ) (f : Curve) : (sheet m M f).length ≤ f.length := by
  induction f with
  | nil => exact le_rfl
  | cons j f ih =>
    rw [sheet,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    exact ih.trans (Nat.le_succ _)

theorem chart_shape {m : ℕ} (M : ℕ) (f : Curve) (h : degreeBound f ≤ m) :
    Shape (depth m) (m+1) (chart m M f).list := by
  induction f with
  | nil => exact Shape.nil
  | cons j f ih =>
    rw [degreeBound,max_le_iff] at h
    rw [chart,fromRows,sheet]
    split
    · rw [List.map_cons,Shape.cons]
      refine ⟨⟨knot_dvd _ _ _,?_⟩,ih h.2⟩
      simp only [exp_size,List.length_map]
      exact h.1.trans (Nat.le_succ _)
    exact ih h.2

theorem chart_sum {m M : ℕ} (hm : 0 < M) (f : Curve) (h : degreeBound f ≤ m)
    (r : ∀ a ∈ rationals f, a.den ∣ M) (x : ℝ) :
    lines (chart m M f).list (width m M*x) =
      (M:ℝ)*(width m M:ℝ)^m * traceVal f x := by
  induction f with
  | nil => exact (mul_zero _).symm
  | cons j f ih =>
    rw [degreeBound,max_le_iff] at h
    rw [rationals,List.forall_mem_cons,denominators_append] at r
    have H := ih h.2 r.2.2
    rw [traceVal,edgeVal,chart,fromRows,sheet]
    by_cases c : j.cut.x < 1
    · have p : 0 < (width m M:ℝ) := by exact_mod_cast width_pos hm m
      have E : (knot m M j.cut.x:ℝ) ≤ width m M*x ↔ (j.cut.x:ℝ) ≤ x := by
        rw [knot_val r.1,mul_le_mul_iff_right₀ p]
      rw [ite_eq_left c,List.map_cons,lines_cons,ray]
      change (if (knot m M j.cut.x:ℝ) ≤ width m M*x then
        eval (expand (width m M) m ((entries j.p).map (scaled M))) (width m M*x) else 0)
          + lines (chart m M f).list (width m M*x) = _
      rw [H,expand_eval _ _ _ (by rw [List.length_map]; exact h.1.trans (Nat.le_succ _)),
        scaled_eval j.p r.2.1]
      simp only [E,c,true_and]
      split <;> ring
    simp only [c,ite_false,false_and,zero_add]
    exact H

theorem chart_val {m M : ℕ} (hm : 0 < M) (f : Curve) (h : degreeBound f ≤ m)
    (r : ∀ a ∈ rationals f, a.den ∣ M) (x : ℝ) :
    (chart m M f).val (width m M*x) = traceVal f x := by
  have P : 0 < M * width m M ^ m := Nat.mul_pos hm (pow_pos (width_pos hm _) _)
  have D : (chart m M f).den = M * width m M ^ m := max_eq_right P
  rw [Chart.val,chart_sum hm f h r,D,Nat.cast_mul,Nat.cast_pow]
  have G : 0 < (M:ℝ) * (width m M:ℝ)^m := by exact_mod_cast P
  exact mul_div_cancel_left₀ _ G.ne'

end Ruler170.Rapid.Construct
open Ruler170.Rapid.Construct
#print axioms chart_shape
#print axioms chart_val
