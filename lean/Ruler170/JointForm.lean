module

public import Ruler170.JointBudget

/-! Una única estimación para el bloque del núcleo sobre el complemento de los escalones. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)
open Ruler170.Shares

namespace Joint

variable {f g : ℝ → ℝ} {C : Action} {A : Axes}

theorem weight_sum (x : Cell → ℝ) (q : Frame g) (e : perpendicular g) :
    Spectral.weight (Forms.step x + Forms.step x + g) = 4*Gram.norm2 x + Spectral.weight g := by
  let h := step_frame x
  have K := (h.add h).add q
  rw [← square,dot_add K.signal (h.add h).signal q.signal,dot_add K.signal h.signal h.signal,
    symm _ (Forms.step x),symm _ g,dot_add h.signal (h.add h).signal q.signal,
    dot_add q.signal (h.add h).signal q.signal,dot_add h.signal h.signal h.signal,
    dot_add q.signal h.signal h.signal,symm (Forms.step x) g,e x,square,square,step_weight]
  ring

theorem crossing (x : Cell → ℝ) (q : Frame g) (e : perpendicular g)
    (h : C.Bound 0.00382) :
    (2 * dot g (C.act (Forms.step x)) + C.form g)^2 ≤
      0.00382^2 * ((4*Gram.norm2 x + Spectral.weight g)*Spectral.weight g) := by
  have t := step_frame x
  have m := (t.add t).add q
  have H := C.mixed h m q.signal e
  rw [weight_sum x q e,C.swap q m,symm _ (C.act g),
    dot_add (C.map q) (t.add t).signal q.signal,dot_add (C.map q) t.signal t.signal,
    symm (C.act g) g,symm (C.act g) (Forms.step x),C.swap t q,← two_mul] at H
  exact H

theorem killed {f₁ f₂ : Cell → ℝ} (u : A.u = Forms.step f₁) (v : A.v = Forms.step f₂)
    (a : Signal g) (e : perpendicular g) :
    dot g ((remove A).act f) = 0 := by
  rw [projection _ a,u,v,e f₁,e f₂,mul_zero,mul_zero,add_zero]

theorem band_cost {D : Form} {a z w : ℝ} {x : Cell → ℝ}
    (hd : 0 ≤ Gram.value D x) (hw : 0 ≤ w)
    (hz : z^2 ≤ w * (a^2 * Gram.value D x)) {g : ℝ} (p : 0 < g) :
    -(5*a^2*Gram.value D x/g + g/5*w) ≤ 2*z := by
  apply young (by positivity) (by positivity)
  exact hz.trans_eq (by field_simp)

theorem schur {D M : Form} {a b d w z : ℝ} {x : Cell → ℝ}
    (m : Gram.Test (Gram.schur M D a d)) (h : d ∈ Icc 0.019 0.0263)
    (hd : 0 ≤ Gram.value D x) (hw : 0 ≤ w)
    (B : b^2 ≤ w * (a^2 * Gram.value D x))
    (C : z^2 ≤ 0.00382^2 * ((4*Gram.norm2 x+w)*w)) :
    Gram.margin * (Gram.norm2 x+w) ≤
      Gram.value M x + 2*b + z + (d+Gram.margin+0.002433)*w := by
  have p : 0 < d := lt_of_lt_of_le (by norm_num) h.1
  have G := Gram.discrete m p x
  have L : 5*a^2*Gram.value D x/d + rate d * Gram.norm2 x ≤
      Gram.value M x - Gram.margin * Gram.norm2 x := by
    rw [rate,div_mul_eq_mul_div,← add_div,div_le_iff₀ p,mul_comm _ d]
    exact G
  linarith only [L,band_cost hd hw B p,pay h hw (Gram.norm2_nonneg x) C]

end Joint
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Joint
#check @weight_sum
#check @crossing
#check @killed
#check @schur
#print axioms weight_sum
#print axioms crossing
#print axioms killed
#print axioms schur
