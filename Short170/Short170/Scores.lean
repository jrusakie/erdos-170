module

public import Short170.Algorithm
public import AutocorrRulers.Profile
public import Mathlib.Tactic

/-! # A strict height profile with rational entries from one finite scan -/

@[expose] public section
open Ruler170 Finset AutocorrRulers.Profile HeightProfile
namespace Short170

def last (t : ℕ) := t^3-2*t+1
def root (t : ℕ) := Nat.sqrt (t^7 / count t)
noncomputable def unit (t : ℕ) : ℝ := ((root t:ℝ)+1)/(t:ℝ)^5
noncomputable def strip (t : ℕ) : ℝ := 2/(3*(t:ℝ)^2)
noncomputable def endpoint (t : ℕ) : ℝ := 3/(2*(t:ℝ))+1/(2*(t:ℝ)^2)

theorem scan (t : ℕ) :
    ∃ a : Fin (t^3) → ℕ, (∑ i, a i) = t^4 ∧
      ∀ d ≤ last t, count t ≤ lag a d := by
  let f (z : Fin (t^3) → ℕ) := (range (last t+1)).inf' nonempty_range_add_one (lag z)
  have hn : (finAntidiagonal (t^3) (t^4)).Nonempty :=
    ⟨fun _ => t,by simp [pow_succ]⟩
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup _ hn f
  refine ⟨a,mem_finAntidiagonal.mp ha,fun d hd => ?_⟩
  change (finAntidiagonal (t^3) (t^4)).sup f ≤ _
  rw [he]
  exact inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hd))

theorem main_margin {t : ℕ} (ht : 0 < t) (hb : 0 < count t) :
    1 < (t:ℝ)^3 * (unit t ^ 2 * count t) := by
  have h : t^7 < (root t+1)^2 * count t :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' _)
  have h' : (t:ℝ)^7 < ((root t:ℝ)+1)^2 * count t := by exact_mod_cast h
  have hp : (0:ℝ)<t := by positivity
  dsimp [unit]
  field_simp
  nlinarith only [h']

theorem edge_margin {t : ℕ} (ht : 0 < t) :
    1 < (t:ℝ)^3 * (endpoint t * strip t) := by
  have hp : (0:ℝ)<t := by positivity
  unfold endpoint strip
  field_simp
  linarith

noncomputable def profile {t : ℕ} (a : Fin (t^3) → ℕ) : HeightProfile (t^3) where
  bins := fun i => unit t*a i + if last t ≤ i.val then strip t else 0
  atomL := endpoint t
  atomR := 0
  hbins := by intro i; unfold unit strip; split <;> positivity
  hatomL := by unfold endpoint; positivity
  hatomR := le_rfl

theorem floor_bin {t : ℕ} (a : Fin (t^3) → ℕ) (i : Fin (t^3)) :
    unit t*a i ≤ (profile a).bins i := by
  simp only [profile]
  exact le_add_of_nonneg_right (by unfold strip; split <;> positivity)

/-- Inject the ordinary lag sum into the directional test. All extra terms
    are nonnegative, including both endpoint contributions. -/
theorem lag_score {t : ℕ} (a : Fin (t^3) → ℕ) (i : Fin (t^3)) (e : Fin 2) :
    (t:ℝ)^3 * (unit t^2 * lag a (i.val+e.val)) ≤ CPlus (profile a) (profile a) i e := by
  let b := profile a
  let d := i.val+e.val
  let f (x : Fin (t^3)) := b.bins x*b.binAt (x.val+i.val+e.val)
  let inc : Fin (t^3-d) ↪ Fin (t^3) :=
    ⟨fun j => ⟨j,j.isLt.trans_le (Nat.sub_le ..)⟩,
      by intro j l h; exact Fin.ext (congrArg (fun x : Fin (t^3) => x.val) h)⟩
  unfold CPlus
  rw [Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : 0 ≤ b.atomL * b.bins i := mul_nonneg b.hatomL (b.hbins i)
  have h2 : 0 ≤ b.atomR * b.bins ⟨t^3-1-i.val,by omega⟩ :=
    mul_nonneg b.hatomR (b.hbins _)
  apply le_trans _ (le_add_of_nonneg_right h2)
  apply le_trans _ (le_add_of_nonneg_right h1)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=univ.map inc) (t:=univ)
    (subset_univ _) (f:=f) fun j _ _ => mul_nonneg (b.hbins j) (b.binAt_nonneg _))
  rw [sum_map,lag,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j _
  let k : Fin (t^3) := ⟨j.val+d,by have := j.isLt; omega⟩
  have he : b.binAt ((inc j).val+i.val+e.val) = b.bins k := by
    change b.binAt (j.val+i.val+e.val) = _
    rw [add_assoc]
    exact b.binAt_of_lt k.isLt
  change unit t^2 * ((a (inc j) * a k:ℕ):ℝ) ≤ b.bins (inc j) * b.binAt _
  rw [he,Nat.cast_mul,sq,mul_mul_mul_comm]
  exact mul_le_mul (floor_bin a _) (floor_bin a _) (by unfold unit; positivity) (b.hbins _)

theorem strict {t : ℕ} (ht : 0 < t) (hb : 0 < count t) (a : Fin (t^3) → ℕ)
    (ha : ∀ d ≤ last t, count t ≤ lag a d) (i : Fin (t^3)) (e : Fin 2) :
    1 < CPlus (profile a) (profile a) i e := by
  by_cases h : i.val < last t
  · have hd : i.val+e.val ≤ last t := by omega
    apply (main_margin ht hb).trans_le
    apply le_trans _ (lag_score a i e)
    gcongr
    exact ha _ hd
  · let b := profile a
    have hu : strip t ≤ b.bins i := by
      simp only [b,profile,ite_eq_left (le_of_not_gt h)]
      exact le_add_of_nonneg_left (by unfold unit; positivity)
    have h1 : 0 ≤ ∑ j : Fin (t^3), b.bins j * b.binAt (j.val+i.val+e.val) :=
      sum_nonneg fun j _ => mul_nonneg (b.hbins j) (b.binAt_nonneg _)
    have h2 : 0 ≤ b.atomR * b.bins ⟨t^3-1-i.val,by omega⟩ :=
      mul_nonneg b.hatomR (b.hbins _)
    apply (edge_margin ht).trans_le
    unfold CPlus
    rw [Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left hu b.hatomL).trans
      (le_add_of_nonneg_left h1)).trans (le_add_of_nonneg_right h2)) (by positivity)

end Short170
