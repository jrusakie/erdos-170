module

public import Ruler170.JetHChain
public import Ruler170.JetLink

/-!
# Real residuals of the forward equation

The integral uses two almost-everywhere approximations. The direct term
uses the closed final panel, including its value at one.
-/

@[expose] public section
open Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

theorem cA_eq : (cA:ℝ) / S = a₀ := by norm_num [cA,A,S,a₀]

theorem evalT_agree (p : Track) (u : Train) (h : p.test u = true) (s : ℤ) (x : ℝ) :
    evalT u s x = evalT p.seq s x := by
  rw [evalT,evalT,p.agree u h]

theorem evalT_add (u v : Train) (s : ℤ) (x : ℝ) :
    evalT (u ++ v) s x = evalT u s x + evalT v s x := by
  rw [evalT,read_add,add_div]; rfl

theorem evalT_slide (u : Train) (s : ℤ) (t : ℝ) :
    evalT (shift B u) s (1+t) = evalT u s t := by
  rw [evalT,read_shift,edge_end,add_sub_cancel_left]; rfl

theorem evalT_cA (u : Train) (t : ℝ) :
    evalT (scale cA u) (S*S) t = a₀ * evalT u S t := by
  rw [evalT,read_scale,Int.cast_mul,← div_mul_div_comm,cA_eq]; rfl

theorem constant_read (k : ℤ) {x : ℝ} (h : 0 ≤ x) :
    read [(0,[k])] x = (k:ℝ) := by
  simp [read_cons,read_nil,atom,show edge 0 = 0 by norm_num [edge],h,E_eq,horner]

theorem evalT_offset {x : ℝ} (h : 0 ≤ x) :
    evalT [(0,[-(S*S)])] (S*S) x = -1 := by
  have P : 0 < ((S*S:ℤ):ℝ) := by rw [Int.cast_mul]; exact mul_pos S_pos S_pos
  rw [evalT,constant_read _ h,Int.cast_neg,neg_div,div_self P.ne']

theorem corr_close {f g : Data} (F : Good f) (G : Good g) {t : ℝ} (h : t ≤ 1) :
    |evalT (mix (source f true false) (source g false false)) (S*S) (1+t) -
      corr f.val g.val t| ≤ 3e-69 := by
  rw [corr_eq]
  exact ((near F true).error (near G false) (by linarith only [h] : 1+t ≤ 2)).trans
    (by norm_num)

theorem initial_eval {t : ℝ} (h : 0 ≤ 1+t) :
    evalT initialRows (S*S) (1+t) =
      evalT (mix (source forward true false) (source forward false false)) (S*S) (1+t) +
      (a₀ * evalT (source forward false true) S t + -1) := by
  rw [evalT_agree lead initialRows initialRows_ok]
  change evalT (mix hNeg hPos ++ (shift B (scale cA hEnd) ++ [(0,[-(S*S)])]))
    (S*S) (1+t) = _
  rw [evalT_add,evalT_add,evalT_slide,evalT_cA,evalT_offset h,hNeg_eq,hPos_eq,hEnd_eq]

private theorem forward_error {u v y z : ℝ}
    (d : |u-y| ≤ 1e-70) (e : |v-z| ≤ 3e-69) :
    |v + (a₀*u + -1) - (a₀*y + z - 1)| ≤ 1e-66 := by
  rw [show v + (a₀*u + -1) - (a₀*y + z - 1) = (v-z) + a₀*(u-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add e (mul_le_mul_of_nonneg_left d (abs_nonneg a₀))).trans
    (by norm_num [a₀])

theorem initial_error {t : ℝ} (h : t ∈ Icc 0.160103 1) :
    |evalT initialRows (S*S) (1+t) - (a₀*seed.val t + phi seed.val t - 1)| ≤ 1e-66 := by
  rw [initial_eval (by linarith only [h.1] : 0 ≤ 1+t),← seed_eq]
  exact forward_error (aligned h_good h.2) (corr_close h_good h_good h.2)

/-- The three scans share the same reserve after normalization by S squared. -/
theorem Bounds.transfer {c : Caps} {u : Train} (hu : Bounds c u) {t z m : ℝ}
    (ht : t ∈ Icc 0.160103 1) (err : |evalT u (S*S) (1+t) - z| ≤ 1e-66)
    (cap : (c.target (1+t):ℝ) ≤ m * 1e180 - 1e130) : |z| ≤ m := by
  have H := hu (1+t) ⟨by rw [start_value]; linarith only [ht.1],by linarith only [ht.2]⟩
  have E : |evalT u (S*S) (1+t)| ≤ m - 1e-66 := by
    rw [evalT,abs_div,show |((S*S:ℤ):ℝ)| = 1e180 by norm_num [S]]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 1e180)).mpr
    linarith only [H,cap]
  have L := abs_sub_le z (evalT u (S*S) (1+t)) 0
  rw [sub_zero,sub_zero,abs_sub_comm z] at L
  linarith only [L,E,err]

theorem Caps.at_shift (c : Caps) (t : ℝ) :
    c.target (1+t) =
      if t < b₀-0.000001 then c.left else if t < b₀ then c.last else c.right := by
  have H (s : ℝ) : 1+t < 1+s ↔ t < s := by constructor <;> intro h <;> linarith
  simp only [Caps.target,inner_value,seam_value,H]

theorem h_first (t : ℝ) (h : t ∈ Icc b₀ 1) :
    |a₀*seed.val t + phi seed.val t - 1| ≤ 2.225e-44 := by
  have ht : t ∈ Icc 0.160103 1 := ⟨centre_mem.1.trans h.1,h.2⟩
  apply initialRows_bounds.transfer ht (initial_error ht)
  rw [Caps.at_shift,ite_eq_right (by linarith only [h.1] : ¬ t < b₀-0.000001),
    ite_eq_right h.1.not_gt]
  norm_num [hCaps]

private theorem left_transfer {t m : ℝ} (h : t ∈ Ico 0.160103 b₀)
    (cap : (hCaps.target (1+t):ℝ) ≤ m * 1e180 - 1e130) :
    |phi seed.val t - 1| ≤ m := by
  have ht : t ∈ Icc 0.160103 1 := ⟨h.1,h.2.le.trans (by norm_num [b₀])⟩
  have E := initial_error ht
  rw [h_piece.off t (fun p ↦ h.2.not_ge p.1),mul_zero,zero_add] at E
  exact initialRows_bounds.transfer ht E cap

theorem h_left (t : ℝ) (h : t ∈ Ico 0.160103 b₀) :
    |phi seed.val t - 1| ≤ 0.000181 := by
  apply left_transfer h
  rw [Caps.at_shift,ite_eq_left h.2]
  split <;> norm_num [hCaps]

theorem h_before (t : ℝ) (h : t ∈ Ico (b₀-0.000001) b₀) :
    |phi seed.val t - 1| ≤ 0.000002 := by
  have ht : t ∈ Ico 0.160103 b₀ :=
    ⟨(by norm_num [b₀] : (0.160103:ℝ) ≤ b₀-0.000001).trans h.1,h.2⟩
  apply left_transfer ht
  rw [Caps.at_shift,ite_eq_right h.1.not_gt,ite_eq_left h.2]
  norm_num [hCaps]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.initial_error
#print axioms Ruler170.Jets.h_first
#print axioms Ruler170.Jets.h_left
#print axioms Ruler170.Jets.h_before
