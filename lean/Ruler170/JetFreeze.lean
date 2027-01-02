module

public import Ruler170.JetHResidual
public import Ruler170.EncloseScalar

/-!
# Freezing the direct term to the left of the first knot

Only the direct term is extended. Both inputs of each convolution keep
their original support. The additional pulses live in the shifted coordinate.
-/

@[expose] public section
open Set
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

def vLevel : ℤ :=
  161928485355505624137728721054051147272996205444971138300000000000000000000000000000000000
def pLevel : ℤ :=
  5282904404161606364416454679361967637335568605278651756800000000000000000000000000000000000

/-- The numerator of the value at the first knot. -/
def firstValue (f : Data) : ℤ :=
  match f.rows with
  | [] => 0
  | u::_ => atLeft (scaled u.z)

/-- Two fractions are compared through their integer products. -/
theorem zeroValue_eq {f : Data} {k s : ℤ} (e : firstValue f*s = k*f.denom)
    (p : f.denom ≠ 0) (q : s ≠ 0) : zeroValue f = (k:ℚ)/s := by
  have a : (f.denom:ℚ) ≠ 0 := Int.cast_ne_zero.mpr p
  have b : (s:ℚ) ≠ 0 := Int.cast_ne_zero.mpr q
  have E : zeroValue f = (firstValue f:ℚ)/f.denom := by
    unfold zeroValue firstValue
    cases f.rows with
    | nil => rw [Int.cast_zero,zero_div]
    | cons u l => rfl
  rw [E,div_eq_div_iff a b]
  exact_mod_cast e

theorem vLevel_eq : zeroValue dual = (vLevel:ℚ)/S :=
  zeroValue_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem pLevel_eq : zeroValue slope = (pLevel:ℚ)/S :=
  zeroValue_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem level_value {f : Data} {k : ℤ} (v : f.valid = true)
    (e : zeroValue f = (k:ℚ)/S) : f.val b₀ = (k:ℝ)/S := by
  rw [Enclose.first v,e,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]

theorem direct_before {f : Data} (v : f.valid = true) {t : ℝ} (h : t < b₀) :
    read (source f false true) t = 0 := by
  rw [source,read_gather,raw]
  suffices H : ∀ l : List Panel, (∀ u ∈ l, u ∈ f.rows) →
      read (l.flatMap (segment f false true)) t = 0 from H _ (fun _ i ↦ i)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons u l ih =>
    intro m
    have a := Chain.inside (Data.ok v) (m u List.mem_cons_self)
    have L : t < edge (index false true u) := by
      rw [← knot_eq] at h
      exact h.trans_le (edge_le.mpr a.1)
    have R := L.trans_le (index_le u a.2.1 false)
    rw [List.flatMap_cons,read_add,ih (fun z hz ↦ m z (List.mem_cons_of_mem u hz)),
      add_zero,segment_eq,atom_zero L,atom_zero R]
    split <;> exact sub_self _

def hold (k : ℤ) : Train := [(0,[k]),(seam,[-k])]
def frozen (u : Train) (k : ℤ) : Train := shift B u ++ hold k

theorem hold_read (k : ℤ) {t : ℝ} (h : 0 ≤ 1+t) :
    read (hold k) (1+t) = if t < b₀ then (k:ℝ) else 0 := by
  change read ([(0,[k])] ++ [(seam,[-k])]) (1+t) = _
  rw [read_add,constant_read _ h,read_cons,read_nil,add_zero,atom]
  have H : 1+b₀ ≤ 1+t ↔ b₀ ≤ t := by constructor <;> intro e <;> linarith
  by_cases e : t < b₀
  · simp [seam_value,H,e,e.not_ge]
  simp [seam_value,H,e,le_of_not_gt e,E_eq,horner]

theorem frozen_left {f : Data} {k : ℤ} (v : f.valid = true)
    (e : zeroValue f = (k:ℚ)/S) {t : ℝ} (l : 0 ≤ 1+t) (h : t < b₀) :
    evalT (frozen (source f false true) k) S (1+t) = f.val b₀ := by
  rw [frozen,evalT_add,evalT_slide,evalT,direct_before v h,zero_div,zero_add,
    evalT,hold_read k l,ite_eq_left h,level_value v e]

theorem frozen_right (u : Train) (k : ℤ) {t : ℝ} (h : b₀ ≤ t) :
    evalT (frozen u k) S (1+t) = evalT u S t := by
  have l : 0 ≤ 1+t := by linarith only [h,centre_mem.1]
  rw [frozen,evalT_add,evalT_slide,show evalT (hold k) S (1+t) = 0 by
    rw [evalT,hold_read k l,ite_eq_right h.not_gt,zero_div],add_zero]

theorem frozen_close {f : Data} {k : ℤ} (v : Good f) (e : zeroValue f = (k:ℚ)/S)
    {t : ℝ} (h : t ∈ Icc 0.160103 1) :
    |evalT (frozen (source f false true) k) S (1+t) - f.val (max b₀ t)| ≤ 1e-70 := by
  rcases lt_or_ge t b₀ with a|a
  · rw [frozen_left v.valid e (by linarith only [h.1]) a,max_eq_left a.le,sub_self,abs_zero]
    norm_num
  rw [frozen_right _ _ a,max_eq_right a]
  exact aligned v h.2

theorem ordinary_close {f g : Data} (F : Good f) (G : Good g) {t : ℝ} (h : t ≤ 1) :
    |evalT (mix (source f false false) (source g false false)) (S*S) t -
      conv f.val g.val t| ≤ 3e-69 := by
  exact ((near F false).error (near G false) (by linarith only [h] : t ≤ 2)).trans
    (by norm_num)

theorem evalT_cropped (u : Train) (s : ℤ) {t : ℝ} (h : t ≤ 1) :
    evalT (shift B (crop B u)) s (1+t) = evalT u s t := by
  rw [evalT_slide,evalT,read_crop (by rwa [edge_end] : t ≤ edge B)]; rfl

def adjointTrack (neg pos last : Train) : Track :=
  ((pairTrack neg hPos).plus (((pairTrack pos hPos).cut B).right B)).plus
    (Track.start (scale cA (frozen last vLevel) ++ [(0,[-(S*S)])]))

def adjointCode := adjointTrack (source dual true false) (source dual false false)
  (source dual false true)

theorem adjoint_eval {t : ℝ} (h : t ∈ Icc 0.160103 1) :
    evalT adjointCode.seq (S*S) (1+t) =
      (evalT (mix (source dual true false) (source forward false false)) (S*S) (1+t) +
      evalT (mix (source dual false false) (source forward false false)) (S*S) t) +
      (a₀ * evalT (frozen (source dual false true) vLevel) S (1+t) + -1) := by
  change evalT ((mix (source dual true false) hPos ++
    shift B (crop B (mix (source dual false false) hPos))) ++
    (scale cA (frozen (source dual false true) vLevel) ++ [(0,[-(S*S)])])) (S*S) (1+t) = _
  rw [evalT_add,evalT_add,evalT_add,evalT_cropped _ _ h.2,evalT_cA,
    evalT_offset (by linarith only [h.1] : 0 ≤ 1+t),hPos_eq]

private theorem adjoint_estimate {u v w x y z : ℝ}
    (c : |u-x| ≤ 3e-69) (d : |v-y| ≤ 3e-69) (e : |w-z| ≤ 1e-70) :
    |(u+v) + (a₀*w + -1) - (a₀*z + (y+x) - 1)| ≤ 1e-66 := by
  rw [show (u+v) + (a₀*w + -1) - (a₀*z + (y+x) - 1) =
    ((u-x)+(v-y)) + a₀*(w-z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add c d))
    (mul_le_mul_of_nonneg_left e (abs_nonneg a₀))).trans (by norm_num [a₀])

theorem adjoint_error {t : ℝ} (h : t ∈ Icc 0.160103 1) :
    |evalT adjointCode.seq (S*S) (1+t) -
      (a₀*dual.val (max b₀ t) + symm dual.val seed.val t - 1)| ≤ 1e-66 := by
  rw [adjoint_eval h,symm_eq t (by linarith only [h.2]),← seed_eq]
  exact adjoint_estimate (corr_close v_good h_good h.2) (ordinary_close v_good h_good h.2)
    (frozen_close v_good vLevel_eq h)

/-- The only remaining inputs here are the certified equality and the scan of the same train. -/
theorem adjoint_bridge {u : Train} (ok : adjointCode.test u = true) (H : Bounds vCaps u) :
    (∀ t ∈ Icc b₀ 1, |adj a₀ seed.val dual.val t - 1| ≤ 1e-32) ∧
    ∀ t ∈ Ico 0.160103 b₀, |a₀*dual.val b₀ + symm dual.val seed.val t - 1| ≤ 0.00012 := by
  have E {t : ℝ} (h : t ∈ Icc 0.160103 1) :
      |evalT u (S*S) (1+t) - (a₀*dual.val (max b₀ t) + symm dual.val seed.val t - 1)| ≤
        1e-66 := by
    rw [evalT_agree adjointCode u ok]
    exact adjoint_error h
  constructor
  · intro t h
    have ht : t ∈ Icc 0.160103 1 := ⟨centre_mem.1.trans h.1,h.2⟩
    have e := E ht
    rw [max_eq_right h.1] at e
    unfold adj
    apply H.transfer ht e
    rw [Caps.at_shift,ite_eq_right (by linarith only [h.1] : ¬ t < b₀-0.000001),
      ite_eq_right h.1.not_gt]
    norm_num [vCaps]
  intro t h
  have ht : t ∈ Icc 0.160103 1 := ⟨h.1,h.2.le.trans (by norm_num [b₀])⟩
  have e := E ht
  rw [max_eq_left h.2.le] at e
  apply H.transfer ht e
  rw [Caps.at_shift,ite_eq_left h.2]
  split <;> norm_num [vCaps]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.vLevel_eq
#print axioms Ruler170.Jets.pLevel_eq
#print axioms Ruler170.Jets.frozen_close
#print axioms Ruler170.Jets.adjoint_error
#print axioms Ruler170.Jets.adjoint_bridge
