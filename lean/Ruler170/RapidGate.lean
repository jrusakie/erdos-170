module

public import Ruler170.RapidMargin

/-! El margen de los perfiles, el grado y la rejilla bastan para que el
lector finito acepte. No se presupone que un generador encuentre la pareja. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Control
open Stationary Enclose

namespace Layout
variable {p : Offer} {d : ℕ} {e : ℚ}

theorem passes (L : Layout p d) (H : Margin p e) : p.accept e = true := by
  have V : ((p.grid.d:ℤ):ℝ) = p.grid.d * (1:ℝ) := by simp
  have G : p.g.bounded p.depth p.grid.s p.grid.d 2 = true := by
    refine sufficient L.left L.grid (fun j m ↦ (L.base j m).1) (fun j m ↦ (L.base j m).2)
      (M:=1.65) (by norm_num) (by norm_num) (by norm_num) L.short_ratio (by norm_num) ?_
    apply scaled_bound p.grid.knot.symm V
    intro x hx
    have h := H.base x hx
    rwa [Offer.G,p.grid.on_grid p.g hx] at h
  have Q : p.q.bounded p.depth p.grid.s p.grid.d 1.4 = true := by
    refine sufficient L.left L.grid (fun j m ↦ (L.dual j m).1) (fun j m ↦ (L.dual j m).2)
      (M:=1.3) (by norm_num) (by norm_num) (by norm_num) L.short_ratio (by norm_num) ?_
    apply scaled_bound p.grid.knot.symm V
    intro x hx
    have h := H.dual x hx
    rwa [Offer.Q,p.grid.on_grid p.q hx] at h
  have k : 0 < (e:ℝ) := by exact_mod_cast H.pos
  have K : 0 < (e:ℝ)/2 := half_pos k
  have M : (e:ℝ)/2 ≤ (1-1/8)*e := by linarith
  have A : 0.160103 ≤ p.grid.front := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_ofScientific]
    exact H.front.1
  have B : p.grid.front ≤ 0.160297 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_ofScientific]
    exact H.front.2
  have D : |p.g.sample p.grid.s| ≤ e := by
    have h := H.edge
    rw [Offer.edge_val H.front] at h
    exact_mod_cast h
  have E : |1-Offer.dot p.grid p.q p.g| ≤ e := by
    have h := H.dot
    rw [defect,← Offer.moment H.front] at h
    exact_mod_cast h
  simp only [Offer.accept,Offer.fitsBox,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨A,B,H.atom,D⟩,L.window H⟩,G⟩,Q⟩,E⟩,?_⟩,?_⟩
  · refine sufficient L.left L.grid (fun j m ↦ (L.first j m).1) (fun j m ↦ (L.first j m).2)
      K (by norm_num) (by norm_num) L.long_ratio M ?_
    apply scaled_bound p.grid.knot.symm V
    intro x hx
    rw [Offer.primary H.front hx]
    exact H.primary x hx
  refine sufficient L.left L.grid (fun j m ↦ (L.second j m).1) (fun j m ↦ (L.second j m).2)
    K (by norm_num) (by norm_num) L.long_ratio M ?_
  apply scaled_bound p.grid.knot.symm V
  intro x hx
  rw [Offer.transpose H.front hx (Grid.bounded G (by norm_num)).1 (Grid.bounded Q (by norm_num)).1]
  exact H.transpose x hx

end Layout

theorem dyadic_gap (n : ℕ) (u : ℚ) : |Offer.dyadic n u - u| < (1/2:ℚ)^(n+2) := by
  have a := Int.floor_le ((2:ℚ)^(n+2)*u)
  have b := Int.lt_floor_add_one ((2:ℚ)^(n+2)*u)
  have h : (0:ℚ) < 2^(n+2) := by positivity
  have E : Offer.dyadic n u ≤ u := by
    rw [Offer.dyadic,div_le_iff₀ h,mul_comm u]
    exact a
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr E),Offer.dyadic,div_pow,one_pow,
    sub_lt_iff_lt_add,← add_div,lt_div_iff₀ h,mul_comm u,add_comm (1:ℚ)]
  exact b

theorem tol_square (n : ℕ) : 46000000*(tolerance n)^2 ≤ (1/2:ℚ)^(n+2) := by
  have s : 46000000*(1/2:ℚ)^26 ≤ 1 := by norm_num
  have t : n+2+26 ≤ ((n+1)/2+14)*2 := by omega
  rw [tolerance,← pow_mul]
  calc
    _ ≤ 46000000*(1/2:ℚ)^(n+2+26) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) t) (by norm_num)
    _ = (1/2:ℚ)^(n+2)*(46000000*(1/2:ℚ)^26) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) s

theorem accepted {p : Offer} {n : ℕ} (h : p.accept (tolerance n) = true) :
    verify n p = some (Offer.dyadic n p.massQ) := by
  rw [verify,Offer.certify,ite_eq_left h]
  apply ite_eq_left
  refine (add_lt_add_of_lt_of_le (dyadic_gap n p.massQ) (tol_square n)).trans ?_
  rw [pow_add]
  linarith only [show 0 < (1/2:ℚ)^n by positivity]

theorem guaranteed {p : Offer} {d n : ℕ} (L : Layout p d) (H : Margin p (tolerance n)) :
    verify n p = some (Offer.dyadic n p.massQ) ∧
    |(Offer.dyadic n p.massQ : ℝ)-Exact.Short.answer| < (1/2:ℝ)^n :=
  ⟨accepted (L.passes H),verify_error (accepted (L.passes H))⟩

end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.guaranteed
