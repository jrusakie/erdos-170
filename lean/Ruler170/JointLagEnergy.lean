module

public import Ruler170.JointMirror

/-! Control de la derivada regular de la parte de retardo por simetría. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
noncomputable section


def gradientPhi (T : Table) (s : ℝ) :=
  T.der s - T.der (-s) - 2*(base + T.val s + T.val (-s))

def rate (j s : ℝ) := if b₀ ≤ s then 2*(j-136) else 0

def majorPhi (j : ℝ) (z : ℝ × ℝ) := 136*damp z + 2*(j-136)*far z

theorem majorPhi_eq (j x y : ℝ) :
    majorPhi j (x,y) = (136+rate j (y-x)) * damp (x,y) := by
  by_cases a : b₀ ≤ y-x <;>
    simp only [majorPhi,rate,far,indicator,mem_ofPred_eq,a,ite_true,ite_false] <;> ring

theorem base_limit : 4*base^2 ≤ 136 := by norm_num [base,centre]

variable {T : Table} {j k u : ℝ} {o : ℕ}

namespace Table.Checked

theorem gradient_good (a : T.Checked base j k o u) : Borel.Good (gradientPhi T) := by
  obtain ⟨p,q⟩ := a.good
  have E : Measurable (fun x : ℝ ↦ -x) := by fun_prop
  exact (q.sub (q.comp E)).sub ((((Good.const base).add p).add (p.comp E)).smul 2)

def lag (a : T.Checked base j k o u) : Array2 :=
  weighted a.gradient_good (fun z ↦ z.1-z.2) (fun z ↦ exp (-2*(z.1+z.2-2*b₀)))
    (by fun_prop) (by fun_prop)

theorem lag_val (a : T.Checked base j k o u) {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    a.lag.val x y = gradientPhi T (x-y) * exp (-2*(x+y-2*b₀)) :=
  weighted_eq _ _ _ _ _ p q

theorem lag_half (a : T.Checked base j k o u) {s : ℝ} (p : 0 ≤ s) (h : s ≤ 1) :
    gradientPhi T s ^ 2 + gradientPhi T (-s) ^ 2 ≤ 136+rate j s + (136+rate j (-s)) := by
  have H := Pair.pos
  have f : ¬b₀ ≤ -s := by linarith only [p,H]
  obtain ⟨l,r⟩ := Table.off a.ok (show -s ∉ Icc b₀ 1 from fun e ↦ f e.1)
  simp only [gradientPhi,neg_neg,l,r,rate,ite_eq_right f]
  by_cases c : b₀ ≤ s
  · rw [ite_eq_left c]
    linarith only [(a.energy s ⟨c,h⟩).1]
  obtain ⟨e,w⟩ := Table.off a.ok (show s ∉ Icc b₀ 1 from fun m ↦ c m.1)
  rw [ite_eq_right c,e,w]
  linarith only [base_limit]

theorem lag_energy (a : T.Checked base j k o u) {x y : ℝ} (p : x ∈ mesh) (q : y ∈ mesh) :
    a.lag.val x y ^ 2 + a.lag.val y x ^ 2 ≤ majorPhi j (x,y) + majorPhi j (y,x) := by
  have h : gradientPhi T (x-y) ^ 2 + gradientPhi T (y-x) ^ 2 ≤
      136+rate j (y-x) + (136+rate j (x-y)) := by
    change Spectral.origin ≤ x ∧ x ≤ roof at p
    change Spectral.origin ≤ y ∧ y ≤ roof at q
    rcases le_total y x with c|c
    · have r := a.lag_half (sub_nonneg.mpr c) (by linarith only [p.2,q.1,short])
      rw [neg_sub] at r
      linarith only [r]
    have r := a.lag_half (sub_nonneg.mpr c) (by linarith only [p.1,q.2,short])
    rw [neg_sub] at r
    linarith only [r]
  have sym : damp (y,x) = damp (x,y) := by simp only [damp,add_comm y x]
  have v : exp (-2*(x+y-2*b₀)) ^ 2 = damp (x,y) := by
    unfold damp
    rw [sq,← exp_add]
    congr 1
    ring
  rw [a.lag_val p q,a.lag_val q p,add_comm y x,mul_pow,mul_pow,v,
    majorPhi_eq,majorPhi_eq,sym,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem lag_bound (a : T.Checked base j k o u) (h : 136 ≤ j) :
    a.lag.hs ≤ 136*0.098 + 2*(j-136)*0.026 := by
  have P := damp_int.const_mul (136:ℝ)
  have Q := far_int.const_mul (2*(j-136))
  have J : IntegrableOn (majorPhi j) box plane := P.add Q
  apply (hs_mirror J (fun _ p _ q ↦ a.lag_energy p q)).trans
  unfold majorPhi
  rw [integral_add P Q,integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left damp_sum (by norm_num))
    (mul_le_mul_of_nonneg_left far_sum (by linarith only [h]))

end Table.Checked

theorem lag_top_hs : top_phi.lag.hs ≤ 6.69^2 :=
  (top_phi.lag_bound (by norm_num)).trans (by norm_num)

theorem lag_bottom_hs : bottom_phi.lag.hs ≤ 7.45^2 :=
  (bottom_phi.lag_bound (by norm_num)).trans (by norm_num)

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Table.Checked.lag_bound
#check @lag_top_hs
#check @lag_bottom_hs
#print axioms Table.Checked.lag_bound
#print axioms lag_top_hs
#print axioms lag_bottom_hs
