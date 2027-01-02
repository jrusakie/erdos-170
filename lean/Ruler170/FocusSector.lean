module

public import Ruler170.FocusVector

/-! Precio lineal en un cono. Los semiplanos conservan su validez
también cuando un vector de borde es cero o el cono no es propio. -/

@[expose] public section
open Real
namespace Ruler170.Focus
namespace Vec

def side (p v : Vec) (k : ℤ) := decide
  (0 < p.sq ∧ 0 ≤ p.cross v ∧ (p.dot v)^2 ≤ k^2*p.sq)

def rays (p q v : Vec) (k : ℤ) := decide
  (0 < p.cross q ∧ 0 ≤ p.dot v ∧ 0 ≤ q.dot v ∧
    k^2*p.sq ≤ (p.dot v)^2 ∧ k^2*q.sq ≤ (q.dot v)^2)

def slope (p q v : Vec) (k : ℤ) :=
  (decide (k ≤ 0) && (decide (v.sq ≤ k^2) || p.side v k || q.opp.side v k)) ||
  (decide (0 ≤ k) && rays p q v k)

noncomputable section

variable {p q v : Vec} {k : ℤ} {z : ℂ}

theorem free (e : k ≤ 0) (m : v.sq ≤ k^2) (z : ℂ) :
    (k:ℝ)*‖z‖ ≤ v.lin z := by
  have n : ‖v.point‖ ≤ -(k:ℝ) := by
    apply le_of_sq_le_sq _ (by exact_mod_cast neg_nonneg.mpr e)
    rw [neg_sq,← sq_point]
    exact_mod_cast m
  have d := (abs_le.mp (v.cauchy z)).1
  linarith only [mul_le_mul_of_nonneg_right n (norm_nonneg z),d]

theorem side_le (e : k ≤ 0) (m : p.side v k = true) (h : 0 ≤ p.det z) :
    (k:ℝ)*‖z‖ ≤ v.lin z := by
  rw [side,decide_eq_true_eq] at m
  obtain ⟨i,j,t⟩ := m
  have a : (0:ℝ) < p.sq := by exact_mod_cast i
  have b : (0:ℝ) ≤ p.cross v := by exact_mod_cast j
  have c : |(p.dot v:ℝ)| ≤ -(k:ℝ)*‖p.point‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (by exact_mod_cast neg_nonneg.mpr e) (norm_nonneg _))
    rw [sq_abs,mul_pow,neg_sq,← sq_point]
    exact_mod_cast t
  have d := mul_le_mul c (p.cauchy z) (abs_nonneg _)
    (mul_nonneg (by exact_mod_cast neg_nonneg.mpr e) (norm_nonneg _))
  rw [← abs_mul,show -(k:ℝ)*‖p.point‖*(‖p.point‖*‖z‖) = -(k:ℝ)*‖p.point‖^2*‖z‖ by ring,
    ← sq_point] at d
  apply le_of_mul_le_mul_left _ a
  rw [p.identity v z]
  linarith only [(abs_le.mp d).1,mul_nonneg b h]

theorem ray_le (h : 0 ≤ p.dot v) (t : k^2*p.sq ≤ (p.dot v)^2) :
    (k:ℝ)*‖p.point‖ ≤ p.dot v := by
  apply le_of_sq_le_sq _ (by exact_mod_cast h)
  rw [mul_pow,← sq_point]
  exact_mod_cast t

theorem rays_le (e : 0 ≤ k) (t : rays p q v k = true)
    (a : 0 ≤ p.det z) (b : q.det z ≤ 0) : (k:ℝ)*‖z‖ ≤ v.lin z := by
  rw [rays,decide_eq_true_eq] at t
  obtain ⟨m,c,d,g,h⟩ := t
  have f : (0:ℝ) < p.cross q := by exact_mod_cast m
  apply le_of_mul_le_mul_left _ f
  rw [p.resolve_lin q v z]
  have z₁ := mul_le_mul_of_nonneg_left (ray_le c g) (neg_nonneg.mpr b)
  have z₂ := mul_le_mul_of_nonneg_left (ray_le d h) a
  have z₃ := mul_le_mul_of_nonneg_left (p.norm_resolve q z m a b)
    (by exact_mod_cast e : (0:ℝ) ≤ k)
  linarith only [z₁,z₂,z₃]

theorem slope_le (t : slope p q v k = true) (a : 0 ≤ p.det z) (b : q.det z ≤ 0) :
    (k:ℝ)*‖z‖ ≤ v.lin z := by
  simp only [slope,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at t
  rcases t with ⟨h,((s|s)|r)⟩|⟨h,r⟩
  · exact free h s z
  · exact side_le h s a
  · exact side_le h r (by rw [opp_det]; exact neg_nonneg.mpr b)
  exact rays_le h r a b

end
end Vec
end Ruler170.Focus
open Ruler170.Focus
#print axioms Vec.slope_le
