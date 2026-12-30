module

public import Ruler170.FocusTile
public import Ruler170.SplineExp

/-! Una columna de cualquier signo con el precio de sus cuatro muestras. -/

@[expose] public section
open Real Set
namespace Ruler170.Focus
open Ruler170.Branches.Trees.Turn.Spline
noncomputable section

open Ruler170.Harmonic.Laplace

theorem Col.tax_le (t : Col) :
    3/128*(S:ℝ)*t.rate^4*(1/1000)^4 + 30000 ≤ (t.tax:ℝ) := by
  let k := 3*10^6*t.p^4/(128*D^4)
  have z : 3*10^6*t.p^4 < (k+1)*(128*D^4) :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 128*D^4)).mp (Nat.lt_succ_self _)
  have b : 3*10^6*(t.p:ℝ)^4 < ((k:ℝ)+1)*(128*(D:ℝ)^4) := by exact_mod_cast z
  have a : (t.tax:ℝ) = (k:ℝ)+30001 := by simp only [tax,k,Int.cast_add,Int.cast_natCast]; norm_num
  rw [a,rate]
  have e := dpos
  unfold S
  push_cast
  field_simp
  linarith only [b]

theorem of_samples {w : Word} {x : ℕ → ℤ} {F G H : ℝ → ℝ} {M ε : ℝ} {y : ℤ}
    (d : w.Rep x) (p : Twice F G) (q : Twice G H) (m : ∀ t, -M ≤ H t) (b : 0 ≤ M)
    (e : 0 ≤ ε) (r : ∀ j < 1003, |(x j:ℝ)-(S:ℝ)*F (node j)| ≤ ε)
    (a : (S:ℝ)*(3/128*M*(1/1000)^4)+5/4*ε ≤ (y:ℝ)) :
    (Tile.mk w y).Under F := by
  refine ⟨x,d,?_⟩
  intro j hj u v hu hv eq
  have t := ink_nodes (abs_sub_le_iff.mp (r j (by omega))).2
    (abs_le.mp (r (j+1) (by omega))).2 (abs_le.mp (r (j+2) (by omega))).2
    (abs_sub_le_iff.mp (r (j+3) (by omega))).2 e hu hv eq
  have c := ink_fourth (a := (j:ℝ)/1000) p q m b (by norm_num : (0:ℝ)<1/1000) hu hv eq
  rw [show (j:ℝ)/1000-1/1000=node j by unfold node; ring,
    show (j:ℝ)/1000+v*(1/1000)=place j v by unfold place; ring,
    show (j:ℝ)/1000+2*(1/1000)=node (j+3) by unfold node; push_cast; ring,
    show (j:ℝ)/1000+1/1000=node (j+2) by unfold node; push_cast; ring,
    show (j:ℝ)/1000=node (j+1) by unfold node; push_cast; ring] at c
  simp only [score,ink] at c t ⊢
  linear_combination t + (S:ℝ)*c + a

theorem Col.spin (t : Col) : Spin t.tone ((t.rate:ℂ)*Complex.I) := by
  refine ⟨0,funext fun x ↦ ?_⟩
  unfold tone rot
  rw [Complex.ofReal_mul,add_zero,mul_right_comm]

theorem Col.derive (t : Col) (a b : ℝ) :
    ∃ G H, Twice (fun x ↦ plane a b (t.tone x)) G ∧ Twice G H ∧
      ∀ x, -((|a|+|b|)*t.rate^4) ≤ H x := by
  refine ⟨_,_,t.spin.first a b,t.spin.second a b,fun x ↦ ?_⟩
  have h := fourth_bound a b (((t.rate:ℂ)*Complex.I)^2) (t.tone_unit x).le
  rw [norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,← pow_mul] at h
  exact h

theorem Col.make {t : Col} {f : ℝ → ℝ} {n : ℕ} (a : ℤ)
    (p : (raw n).Rep (atNode n))
    (h : ∀ j < 1003, |(atNode n j:ℝ) - (S:ℝ)*f (node j)| ≤ 24000)
    (c : ∃ G H, Twice (fun x ↦ (a:ℝ)*f x) G ∧ Twice G H ∧
      ∀ x, -(|(a:ℝ)| *t.rate^4) ≤ H x) :
    (Tile.atom n a t.tax).Under (fun x ↦ (a:ℝ)*f x) := by
  obtain ⟨G,H,g,k,m⟩ := c
  apply of_samples (ε := |(a:ℝ)| *24000) (p.scale a) g k m (by positivity) (by positivity)
  · intro j hj
    rw [Int.cast_mul,mul_left_comm (S:ℝ),← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)
  rw [Int.cast_mul,Int.natCast_natAbs,Int.cast_abs]
  linear_combination |(a:ℝ)| * t.tax_le

namespace Col

variable {t : Col}

theorem cos_sample (h : t.check = true) {j : ℕ} (hj : j < 1003) :
    |(t.cosine j:ℝ) - (S:ℝ)*(t.tone (node j)).re| ≤ 24000 := by
  have E := (Complex.abs_re_le_norm _).trans (approximation h hj)
  simpa only [Complex.sub_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,code] using E

theorem sin_sample (h : t.check = true) {j : ℕ} (hj : j < 1003) :
    |(t.sine j:ℝ) - (S:ℝ)*(t.tone (node j)).im| ≤ 24000 := by
  have E := (Complex.abs_im_le_norm _).trans (approximation h hj)
  simpa only [Complex.sub_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,add_zero,code] using E

theorem back_ok (h : t.check = true) (c : ℤ) :
    (t.back c).Under (fun x ↦ (c:ℝ)*(t.tone x).re) := by
  apply make (t := t) c (fit_rows h).2.2.1 (fun _ j ↦ cos_sample h j)
  simpa only [plane,zero_mul,add_zero,abs_zero] using t.derive c 0

theorem front_ok (h : t.check = true) (a b : ℤ) :
    (t.front a b).Under (fun x ↦ plane a b (t.tone x)) := by
  have y : (Tile.atom t.y b t.tax).Under (fun x ↦ (b:ℝ)*(t.tone x).im) := by
    apply make (t := t) b (fit_rows h).2.2.2.1 (fun _ j ↦ sin_sample h j)
    simpa only [plane,zero_mul,zero_add,abs_zero] using t.derive 0 b
  exact (back_ok h a).add y

end Col

end
end Ruler170.Focus
open Ruler170.Focus
#print axioms Col.derive
#print axioms Col.make
#print axioms Col.back_ok
#print axioms Col.front_ok
