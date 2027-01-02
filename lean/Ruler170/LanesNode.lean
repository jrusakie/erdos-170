module

public import Ruler170.LanesArray
public import Ruler170.EncloseOscillation

/-!
# Homogeneous evaluation at an exact mesh coordinate
-/

@[expose] public section
open Finset
namespace Ruler170.Lanes

open Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary Ruler170.Enclose Set

def valZ (x w : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::t => c*w^(t.length+1) + x * valZ x w t

theorem valZ_spec (x w : ℤ) (p : (0:ℝ) < w) (t : List ℤ) :
    (valZ x w t:ℝ) = (w:ℝ)^t.length * eval t (x/w) := by
  induction t with
  | nil => simp [valZ,eval]
  | cons c t ih =>
    rw [valZ,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_mul,ih,List.length_cons,eval,
      pow_succ]
    field_simp

noncomputable def location (m : ℕ) := (m:ℝ) / (400*B)
def position (m : ℕ) (u : Panel) := 2*(m:ℤ)-400*((u.l:ℤ)+u.r)
def baseZ (u : Panel) := 400*((u.r:ℤ)-u.l)
def denom (u : Panel) := 400*(B:ℤ)*D*baseZ u^(scaled u.z).length
def valueZ (m : ℕ) (u : Panel) := (S:ℤ)*((B:ℤ)-knot)*
  valZ (position m u) (baseZ u) (scaled u.z)

theorem baseZ_pos (u : Panel) (h : u.valid = true) : (0:ℝ) < baseZ u := by
  have P : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast Enclose.valid u h)
  push_cast [baseZ]
  exact mul_pos (by norm_num) P

theorem location_arg (m : ℕ) (u : Panel) (h : u.valid = true) :
    arg u (location m) = (position m u:ℝ) / baseZ u := by
  have P := base_pos
  have T : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast Enclose.valid u h)
  unfold arg location position baseZ
  push_cast
  field_simp

theorem H_eq : H = ((B:ℝ)-knot) / (400*B) := by
  rw [H,Mesh.dx,← knot_eq,edge]
  have P := base_pos
  field_simp

theorem denom_pos (u : Panel) (h : u.valid = true) : (0:ℝ) < denom u := by
  have P := base_pos
  have W := baseZ_pos u h
  have L : (0:ℝ) < D := by exact_mod_cast (show 0 < D by decide +kernel)
  push_cast [denom]
  positivity

theorem scaled_value (m : ℕ) (u : Panel) (h : u.valid = true) :
    (valueZ m u:ℝ) = (S:ℝ)*(H*height u (location m)) * (denom u:ℝ) := by
  have P := base_pos
  have W := baseZ_pos u h
  have L : (0:ℝ) < D := by exact_mod_cast (show 0 < D by decide +kernel)
  rw [H_eq,height,location_arg m u h]
  push_cast [valueZ,denom]
  rw [valZ_spec _ _ W]
  field_simp

end Ruler170.Lanes
#print axioms Ruler170.Lanes.scaled_value
