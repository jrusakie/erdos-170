module

public import Ruler170.TapPacket

/-! Anulación exacta de las dos antidiagonales una vez rebasado el último panel. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

open IntegerAxes

theorem final_transition :
    2*b₀ + delay 1177 - dx < 1 ∧ 1 < 2*b₀ + delay 1178 - dx := by
  norm_num [delay,dx,b₀]

theorem anti_void {r : ℤ} (v : Vertex r) {m : ℕ} (h : 1178 ≤ m) :
    (plan chosenTable).antiTap (r/10000) m = 0 := by
  have P : 1 < 2*b₀ + delay m - dx := by
    have H : ((1178:ℕ):ℝ) ≤ m := by exact_mod_cast h
    apply final_transition.2.trans_le
    unfold delay
    linarith only [mul_le_mul_of_nonneg_right H dx_pos.le]
  rw [antiTap_eq,tap]
  suffices H : (∫ x in zone (2*b₀ + delay m),
      (0 + (eta r).val x)*hyper (portion (2*b₀ + delay m) x)) = 0 by rw [H,zero_div]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [(Table.off v.line.ok (fun t ↦ (P.trans hx.1).not_ge t.2)).1,add_zero,zero_mul]

theorem round_zero {k : ℤ} (e : |(0:ℝ) - k| ≤ 0.51) : k = 0 := by
  have q : |(k:ℝ)| < 1 := by rw [zero_sub,abs_neg] at e; exact e.trans_lt (by norm_num)
  have f : |k| < 1 := by exact_mod_cast q
  rw [abs_lt] at f
  omega

theorem void_both {r : ℤ} (v : Vertex r) {m : ℕ} (l : 1178 ≤ m) (h : m < 2831) :
    minusEntry r m = 0 ∧ plusEntry r m = 0 := by
  have M := minus_close v h
  have P := plus_close v h
  rw [Plan.zMinus,anti_void v l,mul_zero,mul_zero] at M
  rw [Plan.zPlus,anti_void v l,mul_zero,mul_zero] at P
  exact ⟨round_zero M,round_zero P⟩

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.final_transition
#check @Cubic.anti_void
#check @Cubic.void_both
#print axioms Cubic.final_transition
#print axioms Cubic.anti_void
#print axioms Cubic.void_both
