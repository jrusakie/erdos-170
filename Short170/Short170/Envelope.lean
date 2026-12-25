module

public import Short170.Transfer
public import Short170.Rational
public import Short170.Floor

/-! # Effective two-sided enclosure and completeness of rational left profiles -/
@[expose] public section
open Ruler170 Filter AutocorrRulers.Profile HeightProfile
namespace Short170

def offers : Set ℝ := {x | ∃ m : ℕ, 2 ≤ m ∧ ∃ b : HeightProfile m,
  RationalLeft b ∧ (∀ i e, 1 < CPlus b b i e) ∧ x=b.mass}

theorem lower_offer : ∀ x ∈ offers, C ≤ x := by
  rintro _ ⟨m,hm,b,_,hb,rfl⟩
  exact upper_profile hm b fun i e => (hb i e).le

theorem offer {t : ℕ} (ht : 2 ≤ t) :
    ∃ x ∈ offers, (t:ℝ)*x = root t + 23/6 - 1/(6*(t:ℝ)) := by
  obtain ⟨a,hs,ha⟩ := scan t
  have hp : 2 ≤ t^3 := (by decide : 2 ≤ 2^3).trans (Nat.pow_le_pow_left ht _)
  exact ⟨_,⟨t^3,hp,profile a,rational a,strict (by omega) (score_positive ht) a ha,rfl⟩,
    price ht hs⟩

theorem coarse : C ≤ 2 := upper.trans (by norm_num [Real.sqrt_le_iff])

theorem above {t : ℕ} (ht : 2 ≤ t) : (t:ℝ)*C < cut t + 23/6 := by
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0<t by omega)
  rcases le_total (3*t) (root t) with h|h
  · have he : cut t = 3*t := min_eq_left h
    rw [he,Nat.cast_mul,Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left coarse hp.le]
  · obtain ⟨x,hx,hp'⟩ := offer ht
    have he : cut t = root t := min_eq_right h
    rw [he]
    exact (mul_le_mul_of_nonneg_left (lower_offer x hx) hp.le).trans_lt
      (hp'.trans_lt (sub_lt_self _ (by positivity)))

theorem cut_bounds {t : ℕ} (ht : 2 ≤ t) :
    (cut t:ℝ)-6 ≤ t*C ∧ (t:ℝ)*C ≤ cut t+4 := ⟨below ht,by linarith [above ht]⟩

/-- After t ≥ 7 the clipping is immaterial and the optimizing grid provides
    a strict rational left-atom profile within 10/t of the true optimum. -/
theorem effective_offer {t : ℕ} (ht : 7 ≤ t) :
    ∃ x ∈ offers, C ≤ x ∧ x < C + 10/(t:ℝ) := by
  have ht2 : 2 ≤ t := by omega
  have h := below ht2
  have hl : (7:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ)<t := by linarith
  have he : cut t = root t := by
    have h' : (cut t : ℝ)<3*t := by linarith [mul_le_mul_of_nonneg_left coarse hp.le]
    have hn : cut t < 3*t := by exact_mod_cast h'
    change min (3*t) (root t) < 3*t at hn
    change min (3*t) (root t) = root t
    exact min_eq_right (show root t ≤ 3*t by omega)
  obtain ⟨x,hx,hprice⟩ := offer ht2
  refine ⟨x,hx,lower_offer x hx,?_⟩
  rw [← he] at hprice
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  linarith [show (0:ℝ) < 1/(6*t) by positivity]

theorem rational_infimum : IsGLB offers C := by
  refine ⟨fun x hx => lower_offer x hx,?_⟩
  intro y hy
  by_contra! h
  have hv : Tendsto (fun t : ℕ => 10/(t:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop 7).and
    (hv.eventually_lt_const (sub_pos.mpr h))).exists
  obtain ⟨x,hx,_,he⟩ := effective_offer ht
  have hh : y ≤ x := hy hx
  linarith

end Short170
