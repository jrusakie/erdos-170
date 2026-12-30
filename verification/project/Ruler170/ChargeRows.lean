module

public import Ruler170.ChargeIntegral

/-!
# Exact rows of the two-level Schur weight

Each translated interval gives a directed integral with a clipped lower
endpoint. Its positive part also handles empty and singleton intervals.
All formulas below refer to the directed row in ChargeIntegral.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Spectral.Schur

def decay (t : ℝ) := exp (-2*t)

def T (r u : ℝ) := ∫ z in Icc (max 0.16 (u-r)) (u+r), decay z

theorem decay_anti : Antitone decay :=
  fun _ _ h ↦ exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (by norm_num))

theorem decay_add (u v : ℝ) : decay (u+v) = decay u * decay v := by
  rw [decay,mul_add,exp_add]
  rfl

theorem decay_integral (l h : ℝ) :
    (∫ z in Icc l h, decay z) = max 0 (decay l - decay h) / 2 := by
  rcases le_or_gt l h with e|e
  · have D (t : ℝ) : HasDerivAt (fun z ↦ -exp (-2*z)/2) (decay t) t := by
      unfold decay
      convert (((hasDerivAt_id' t).const_mul (-2)).exp.neg.div_const 2) using 1
      ring
    rw [max_eq_right (sub_nonneg.mpr (decay_anti e)),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le e,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ -exp (-2*z)/2)
        (fun t _ ↦ D t) (Continuous.intervalIntegrable (by unfold decay; fun_prop) _ _)]
    unfold decay
    ring
  rw [Icc_eq_empty_of_lt e,setIntegral_empty,max_eq_left (sub_nonpos.mpr (decay_anti e.le)),
    zero_div]

theorem T_eval (r u : ℝ) :
    T r u = max 0 (decay (max 0.16 (u-r)) - decay (u+r)) / 2 :=
  decay_integral _ _

private def box (r x : ℝ) :=
  (Icc (0.58-r) (0.58+r)).indicator (fun _ ↦ (1:ℝ)) x

private def cut (r u : ℝ) := (Icc (u-r) (u+r)).indicator decay

private theorem φ_split (x : ℝ) : φ x = box 0.475 x + box 0.25 x / 8 := by
  have B : Icc (0.58-0.475:ℝ) (0.58+0.475) = I := by norm_num [I]
  have C : Icc (0.58-0.25:ℝ) (0.58+0.25) = J := by norm_num [J]
  rw [φ,bump,box,box,B,C]
  by_cases h : x ∈ J
  · rw [indicator_of_mem h,indicator_of_mem h]
  rw [indicator_of_notMem h,indicator_of_notMem h,zero_div]

private theorem cut_box (r u z x : ℝ) (e : x = 0.58+u-z ∨ x = 0.58-u+z) :
    exp (-2*z) * box r x = cut r u z := by
  have E : x ∈ Icc (0.58-r) (0.58+r) ↔ z ∈ Icc (u-r) (u+r) := by
    rw [mem_Icc,mem_Icc]
    rcases e with h|h <;> constructor <;> rintro ⟨l,t⟩ <;> constructor <;> linarith only [h,l,t]
  unfold box cut
  by_cases h : z ∈ Icc (u-r) (u+r)
  · rw [indicator_of_mem (E.mpr h),indicator_of_mem h,mul_one,decay]
  rw [indicator_of_notMem (mt E.mp h),indicator_of_notMem h,mul_zero]

private theorem cut_φ (u z x : ℝ) (e : x = 0.58+u-z ∨ x = 0.58-u+z) :
    exp (-2*z) * φ x = cut 0.475 u z + cut 0.25 u z / 8 := by
  rw [φ_split,mul_add,← mul_div_assoc,cut_box _ u z x e,cut_box _ u z x e]

private theorem cut_int (r u : ℝ) : Integrable (cut r u) (Split.base 0.16) := by
  have H : Integrable decay (Split.base 0.16) :=
    Continuous.integrableOn_Icc (by unfold decay; fun_prop)
  exact H.indicator measurableSet_Icc

private theorem cut_eq {r u : ℝ} (h : u+r ≤ 1) :
    (∫ z, cut r u z ∂Split.base 0.16) = T r u := by
  rw [cut,Split.base,setIntegral_indicator measurableSet_Icc,Icc_inter_Icc,min_eq_right h]
  rfl

def pairSum (r u : ℝ) := T r u + T r (-u)
def total (u : ℝ) := pairSum 0.475 u + pairSum 0.25 u / 8

theorem row_signed (x : ℝ) (hx : x ∈ I) : row x = total (x-0.58) := by
  let u := x-0.58
  have l : -0.475 ≤ u := by dsimp [u]; linarith only [hx.1]
  have h : u ≤ 0.475 := by dsimp [u]; linarith only [hx.2]
  have E : (fun z ↦ exp (-2*z) * (φ (x+z) + φ (x-z))) =
      fun z ↦ (cut 0.475 u z + cut 0.475 (-u) z) +
        (cut 0.25 u z + cut 0.25 (-u) z)/8 := by
    funext z
    rw [mul_add,cut_φ (-u) z (x+z) (Or.inr (by dsimp [u]; ring)),
      cut_φ u z (x-z) (Or.inl (by dsimp [u]; ring))]
    ring
  have L : Integrable (fun z ↦ cut 0.475 u z + cut 0.475 (-u) z) (Split.base 0.16) :=
    (cut_int 0.475 u).add (cut_int 0.475 (-u))
  have R : Integrable (fun z ↦ cut 0.25 u z + cut 0.25 (-u) z) (Split.base 0.16) :=
    (cut_int 0.25 u).add (cut_int 0.25 (-u))
  rw [row,E,integral_add L (R.div_const 8),integral_div,
    integral_add (cut_int _ _) (cut_int _ _),integral_add (cut_int _ _) (cut_int _ _),
    cut_eq (show u+0.475 ≤ 1 by linarith only [h]),
    cut_eq (show -u+0.475 ≤ 1 by linarith only [l]),
    cut_eq (show u+0.25 ≤ 1 by linarith only [h]),
    cut_eq (show -u+0.25 ≤ 1 by linarith only [l])]
  rfl

theorem total_even (u : ℝ) : total (-u) = total u := by
  simp only [total,pairSum,neg_neg]
  ring

theorem row_eq (x : ℝ) (hx : x ∈ I) : row x = total |x-0.58| := by
  rw [row_signed x hx]
  rcases le_total 0 (x-0.58) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,total_even]

theorem φ_eq (x : ℝ) (hx : x ∈ I) :
    φ x = if |x-0.58| ≤ 0.25 then 9/8 else 1 := by
  have E : |x-0.58| ≤ 0.25 ↔ x ∈ J := by
    rw [abs_le,J,mem_Icc]
    constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith only [l,h]
  rw [φ,indicator_of_mem hx,bump]
  by_cases h : x ∈ J
  · rw [indicator_of_mem h,ite_eq_left (E.mpr h)]
    norm_num
  rw [indicator_of_notMem h,ite_eq_right (mt E.mp h),add_zero]

theorem T_zero {r u : ℝ} (h : u+r ≤ 0.16) : T r u = 0 := by
  rw [T_eval,max_eq_left (sub_nonpos.mpr (decay_anti
    (h.trans (le_max_left 0.16 (u-r))))),zero_div]

theorem T_partial {r u : ℝ} (a : u-r ≤ 0.16) (b : 0.16 ≤ u+r) :
    T r u = (decay 0.16 - decay r * decay u)/2 := by
  rw [T_eval,max_eq_left a,max_eq_right (sub_nonneg.mpr (decay_anti b)),
    add_comm u r,decay_add]

theorem T_full_bound {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    T r u ≤ (decay (-r) - decay r) * decay u / 2 := by
  have E : (decay (-r) - decay r) * decay u = decay (u-r) - decay (u+r) := by
    rw [sub_eq_add_neg u r,decay_add,decay_add]
    ring
  rw [T_eval,E]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact max_le (sub_nonneg.mpr (decay_anti (by linarith only [hr])))
    (sub_le_sub (decay_anti (le_max_right _ _)) le_rfl)

theorem pair_inner {r u : ℝ} (l : 0 ≤ u) (h : u ≤ r-0.16) :
    2 * pairSum r u = 2*decay 0.16 - decay r * (decay u + decay (-u)) := by
  rw [pairSum,T_partial (r := r) (u := u) (by linarith) (by linarith),
    T_partial (r := r) (u := -u) (by linarith) (by linarith)]
  ring

theorem pair_middle {r u : ℝ} (hr : 0.16 ≤ r) (l : r-0.16 ≤ u) (h : u ≤ r+0.16) :
    2 * pairSum r u = decay 0.16 - decay r * decay u := by
  rw [pairSum,T_zero (r := r) (u := -u) (by linarith),
    T_partial (r := r) (u := u) (by linarith) (by linarith)]
  ring

theorem pair_edge {r u : ℝ} (hr : 0 ≤ r) (l : r-0.16 ≤ u) :
    2 * pairSum r u ≤ (decay (-r) - decay r) * decay u := by
  rw [pairSum,T_zero (r := r) (u := -u) (by linarith),add_zero]
  linarith only [T_full_bound hr u]

theorem rows_of_cases
    (center : ∀ u ∈ Icc (0:ℝ) 0.09, total u ≤ 0.3164 * (9/8))
    (inner : ∀ u ∈ Icc (0.09:ℝ) 0.25, total u ≤ 0.3164 * (9/8))
    (outer : ∀ u ∈ Icc (0.25:ℝ) 0.315, total u ≤ 0.3164)
    (edge : ∀ u ∈ Icc (0.315:ℝ) 0.475, total u ≤ 0.3164) : RowBound := by
  intro x hx
  have H : |x-0.58| ≤ 0.475 := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  rw [row_eq x hx,φ_eq x hx]
  split_ifs with h
  · rcases le_total |x-0.58| 0.09 with a|a
    · exact center _ ⟨abs_nonneg _,a⟩
    exact inner _ ⟨a,h⟩
  rw [mul_one]
  rcases le_total |x-0.58| 0.315 with a|a
  · exact outer _ ⟨(le_of_not_ge h),a⟩
  exact edge _ ⟨a,H⟩

end Ruler170.Spectral.Schur

#check @Ruler170.Spectral.Schur.T_eval
#check @Ruler170.Spectral.Schur.row_eq
#check @Ruler170.Spectral.Schur.rows_of_cases
#print axioms Ruler170.Spectral.Schur.T_eval
#print axioms Ruler170.Spectral.Schur.row_eq
#print axioms Ruler170.Spectral.Schur.φ_eq
#print axioms Ruler170.Spectral.Schur.pair_inner
#print axioms Ruler170.Spectral.Schur.pair_middle
#print axioms Ruler170.Spectral.Schur.pair_edge
#print axioms Ruler170.Spectral.Schur.rows_of_cases
