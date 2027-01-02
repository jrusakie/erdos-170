module

public import Ruler170.EncloseScalar

/-!
# An exact L1 budget for the slope panels

Use the signed integral on panels of constant sign. Only the panel
with a sign change needs a uniform absolute bound.
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable def piece (f : Data) (u : Panel) (x : ℝ) := u.poly.val x / f.scale

def signedArea (f : Data) (u : Panel) := (u.numerator:ℚ)/denominator/f.scale

def narrow (f : Data) (u : Panel) (y : Box) :=
  run (scaled u.z) f.denom y 0 ⟨-unit,unit⟩

def good (f : Data) (u : Panel) :=
  narrow f u ⟨0,6000000⟩ || narrow f u ⟨-6000000,0⟩ || narrow f u ⟨-2100000,2100000⟩

def bill (f : Data) (u : Panel) : ℚ :=
  if narrow f u ⟨0,6000000⟩ then signedArea f u else
  if narrow f u ⟨-6000000,0⟩ then -signedArea f u else
  (u.r/B-u.l/B)*2.1

theorem unit_arg {u : Panel} {x : ℝ} (a : u.valid = true) (b : x ∈ hull u) :
    (Box.mk (-unit) unit).Holds (unit*arg u x) := by
  have P : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast valid u a)
  have L := (div_le_iff₀ base_pos).mp b.1
  have R := (le_div_iff₀ base_pos).mp b.2
  have X : -1 ≤ arg u x := (le_div_iff₀ P).mpr (by linarith only [L])
  have Y : arg u x ≤ 1 := (div_le_iff₀ P).mpr (by linarith only [R])
  simp only [Box.Holds,Int.cast_neg]
  constructor
  · simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left X unit_pos.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left Y unit_pos.le

variable {f : Data} {u : Panel} (v : f.valid = true) (a : u.valid = true)

include a in
theorem piece_area (f : Data) :
    Integrable (piece f u) ∧ (∫ x, piece f u x) = (signedArea f u:ℝ) := by
  obtain ⟨H,E⟩ := u.evaluate a
  exact ⟨H.div_const _,by unfold piece; rw [integral_div,E,signedArea]; push_cast; rfl⟩

include v a in
theorem piece_bound {l r : ℤ} (e : narrow f u ⟨l,r⟩ = true)
    (j : l ≤ 0) (k : 0 ≤ r) (x : ℝ) :
    l/1000000 ≤ piece f u x ∧ piece f u x ≤ r/1000000 := by
  rw [piece,single u x a]
  by_cases b : x ∈ domain u
  · have H := from_box (sound (Data.denom_pos v) (unit_arg a (Chain.contains b)) e)
    rw [indicator_of_mem b,height,div_div]
    simp only [Data.denom,Int.cast_mul,Int.cast_natCast] at H
    exact H
  rw [indicator_of_notMem b,zero_div]
  exact ⟨div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast j) (by norm_num),
    div_nonneg (by exact_mod_cast k) (by norm_num)⟩

end Ruler170.Enclose
#print axioms Ruler170.Enclose.piece_bound
