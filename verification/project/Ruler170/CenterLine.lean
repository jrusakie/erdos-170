module

public import Ruler170.CenterPolygon

/-! Significado real de la comparación entera y control hasta el nudo móvil. -/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets.Ranges
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Polygon

theorem accuracy {t : ℝ} (p : 0 ≤ t) {i : ℕ} {a : ℤ} {d : Nodes} {U : Track}
    {l r : ℕ} (e : Verified (errorT U i a d) [⟨l,r,125⟩])
    (m : edge i + t ∈ Icc (edge (tick l)) (edge (tick r))) :
    |read U.seq (edge i + t) / (10:ℝ)^180 - (coeff a + line d t)| ≤ 0.00125 := by
  have H := e ⟨l,r,125⟩ List.mem_cons_self _ m
  change |read (scale 1000 (diff U ((form a d).right i)).seq) (edge i+t) / (10:ℝ)^180| +
    4e-12 ≤ (125:ℕ)/ (100:ℝ) at H
  rw [read_scale,difference] at H
  have Q : read ((form a d).right i).seq (edge i+t) =
      10^180*(coeff a + line d t) := by
    change read (shift i (form a d).seq) (edge i+t) = _
    rw [read_shift,add_sub_cancel_left,form_eq _ _ p]
  rw [Q] at H
  norm_num only [Int.cast_ofNat,Nat.cast_ofNat] at H
  rw [abs_le]
  have J := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1 / 250000000000)).trans H
  constructor <;> linarith only [abs_le.mp J]

theorem near {b x : ℝ} (hb : b ≤ 0.1602) (hx : x ≤ b) {d : Nodes}
    (m : ∀ z ∈ d, 1600 ≤ z.1) :
    |line d x - line d b| ≤ (front d:ℝ) * (0.0002/10^7) := by
  induction d with
  | nil => simp [line,front]
  | cons z d ih =>
    obtain ⟨i,k⟩ := z
    have H := ih fun z hz ↦ m z (List.mem_cons_of_mem _ hz)
    have h : 1600 ≤ i := m _ List.mem_cons_self
    rw [line,line,front,add_sub_add_comm]
    refine (abs_add_le ..).trans ?_
    rw [Int.cast_add,add_mul]
    apply add_le_add _ H
    by_cases q : i < 1602
    · have l : 0.16 ≤ place i := by
        rw [show (0.16:ℝ) = place 1600 by norm_num [place,edge,loc,B]]
        exact edge_le.mpr (Nat.mul_le_mul_right _ h)
      have e : |hinge (place i) x - hinge (place i) b| ≤ 0.0002 := by
        have u : hinge (place i) b ≤ 0.0002 :=
          max_le (by linarith only [hb,l]) (by norm_num)
        have v : hinge (place i) x ≤ hinge (place i) b :=
          max_le_max (by linarith only [hx] : x-place i ≤ b-place i) le_rfl
        have p : 0 ≤ hinge (place i) x := le_max_right _ _
        exact abs_le.mpr ⟨by linarith only [u,p], by linarith only [v]⟩
      rw [ite_eq_left q,Int.cast_abs,← mul_sub,abs_mul,coeff,abs_div,
        abs_of_pos (by norm_num : (0:ℝ)<10^7)]
      apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ |(k:ℝ)|/10^7)).trans_eq
      ring
    have a : 0.1602 ≤ place i := by
      rw [show (0.1602:ℝ) = place 1602 by norm_num [place,edge,loc,B]]
      exact edge_le.mpr (Nat.mul_le_mul_right _ (le_of_not_gt q))
    rw [ite_eq_right q,hinge,hinge,max_eq_right (sub_nonpos.mpr (hx.trans (hb.trans a))),
      max_eq_right (sub_nonpos.mpr (hb.trans a))]
    simp

theorem properties {d : Nodes} {n : ℤ} (e : Valid d n = true) :
    (full d : ℝ)/10^7 ≤ n ∧
    ∀ b ≤ (0.1602:ℝ), ∀ x ≤ b, |line d x - line d b| ≤ 0.002 := by
  simp only [Valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at e
  have E : (front d:ℝ) ≤ 10^8 := by exact_mod_cast e.1.2
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast e.1.1
  intro b hb x hx
  exact (near hb hx e.2).trans (by linarith only [E])

def total : Nodes → ℤ
  | [] => 0
  | (_,k)::d => k+total d

theorem linear {d : Nodes} (e : ∀ z ∈ d, z.1 ≤ 8500) {t : ℝ} (h : 0.85 ≤ t) :
    line d t - line d 0.85 = coeff (total d) * (t-0.85) := by
  induction d with
  | nil => simp [total,line,coeff]
  | cons z d ih =>
    obtain ⟨i,k⟩ := z
    have H := ih fun z hz ↦ e z (List.mem_cons_of_mem _ hz)
    have K : place i ≤ 0.85 := by
      rw [show (0.85:ℝ) = place 8500 by norm_num [place,edge,loc,B]]
      exact edge_le.mpr (Nat.mul_le_mul_right _ (e _ List.mem_cons_self))
    rw [line,line,total,add_sub_add_comm,H,hinge,hinge,max_eq_left (sub_nonneg.mpr (K.trans h)),
      max_eq_left (sub_nonneg.mpr K)]
    unfold coeff
    push_cast
    ring

end Polygon

end
end Ruler170.Jets.Ranges
open Ruler170.Jets.Ranges
#check @Polygon.accuracy
#check @Polygon.properties
#print axioms Polygon.accuracy
#print axioms Polygon.linear
#print axioms Polygon.properties
