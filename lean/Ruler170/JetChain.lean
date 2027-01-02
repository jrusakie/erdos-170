module

public import Ruler170.JetScan

/-!
# What the local checks imply at every real abscissa
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

namespace Caps

variable {c : Caps} {a p d : Pulse} {x : ℝ} {u : Train}

theorem cell_ok (h : c.cell a p = true) :
    a.1 ≤ p.1 ∧ p.1 ≤ stop ∧ a.2.length ≤ 60 ∧
      (p.1 ≤ xstart ∨ check a.2 (p.1-a.1) (c.level p.1) = true) := by
  simp only [cell,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem before (h : c.scan a u d = true) (e : x < edge a.1) : read u x = 0 := by
  induction u generalizing a with
  | nil => rfl
  | cons p u ih =>
    rw [scan,Bool.and_eq_true] at h
    have H := e.trans_le (edge_le.mpr (cell_ok h.1).1)
    rw [read_cons,atom,ite_eq_right H.not_ge,ih h.2 H,zero_add]

theorem finite (k : ℕ) (h : k ≤ 60) : (8:ℝ)^k ≤ 1e60 := by
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) h).trans (by norm_num)

theorem inside (h : c.cell a p = true) (v : c.valid) (b : edge xstart ≤ x)
    (l : edge a.1 ≤ x) (r : x < edge p.1) :
    |E a.2 (x-edge a.1)| ≤ (c.target x:ℝ)+1e60 := by
  obtain ⟨m,n,k,hc⟩ := cell_ok h
  have I : edge (p.1-a.1) ≤ 2 := by
    rw [← end_value,edge_le]
    exact (Nat.sub_le _ _).trans n
  have Y : x-edge a.1 ∈ Icc (0:ℝ) (edge (p.1-a.1)) := by
    rw [edge_sub m]
    exact ⟨sub_nonneg.mpr l,by linarith only [r]⟩
  have Q : check a.2 (p.1-a.1) (c.level p.1) = true :=
    hc.resolve_left fun z ↦ r.not_ge ((edge_le.mpr z).trans b)
  apply (check_ok I Q Y).trans
  exact add_le_add (by exact_mod_cast c.level_le v r)
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 8) _).trans (finite _ k))

theorem estimate (v : c.valid) (h : c.scan a u d = true) (z : x ∈ Icc (edge xstart) 2)
    (l : edge a.1 ≤ x)
    (last : edge d.1 ≤ x → |E d.2 (x-edge d.1)| ≤ (c.target x:ℝ)) :
    |E a.2 (x-edge a.1) + read u x| ≤ (c.target x:ℝ) + u.length * 1e60 := by
  induction u generalizing a with
  | nil =>
    rw [scan,beq_iff_eq] at h
    subst a
    simpa only [read_nil,add_zero,List.length_nil,Nat.cast_zero,zero_mul] using last l
  | cons p u ih =>
    rw [scan,Bool.and_eq_true] at h
    obtain ⟨m,_,k,_⟩ := cell_ok h.1
    rw [read_cons,atom,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases q : edge p.1 ≤ x
    · rw [ite_eq_left q]
      have K := ih h.2 q
      change |E (add (move (p.1-a.1) a.2) p.2) (x-edge p.1) + read u x| ≤ _ at K
      rw [E_add] at K
      have W := (advance (p := a.2) m ⟨q,z.2⟩).trans (finite _ k)
      rw [abs_le] at W K ⊢
      constructor <;> linarith only [W.1,W.2,K.1,K.2]
    have M := lt_of_not_ge q
    rw [ite_eq_right q,before h.2 M,zero_add,add_zero]
    apply (inside h.1 v z.1 l M).trans
    have L : (0:ℝ) ≤ u.length := by positivity
    linarith only [L]

end Caps

end

end Ruler170.Jets
#print axioms Ruler170.Jets.Caps.estimate
