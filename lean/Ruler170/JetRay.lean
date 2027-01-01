module

public import Ruler170.JetEndpoint

/-!
# The two possible endpoint activations
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def pulse (f : Data) (u : Panel) (r front : Bool) : Pulse :=
  (index r front u,terms f u r front)

def segment (f : Data) (r last : Bool) (u : Panel) : Train :=
  let v := pulse f u r true
  let w := pulse f u r false
  if last && u.r == B then [v] else [v,(w.1,mul (-1) w.2)]

def raw (f : Data) (r last : Bool) := f.rows.flatMap (segment f r last)
def source (f : Data) (r last : Bool) := gather (raw f r last)

def target (f : Data) (u : Panel) (r : Bool) (x : ℝ) :=
  (S:ℝ)*(height u (point r x)/f.scale)

def hit (r last : Bool) (u : Panel) (x : ℝ) : Prop :=
  edge (index r true u) ≤ x ∧ ((last = true ∧ u.r = B) ∨ x < edge (index r false u))

theorem endpoint_bound {f : Data} {u : Panel} (v : f.valid = true)
    (a : u.valid = true) (b : u.r ≤ B) (r front : Bool) {x : ℝ} (p : x ≤ 2)
    (e : edge (index r front u) ≤ x) :
    |atom (pulse f u r front) x - target f u r x| ≤ 1e17 := by
  have P : |x - edge (index r front u)| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [e],by linarith only [p,edge_pos (index r front u)]⟩
  have H := quant_error (speed r) _ (length_pos a) (translate (offset r front) (scaled u.z))
    0 S _ (Data.denom_pos v) P
  rw [translate_ok,← index_arg a b,translate_len] at H
  have K : (4:ℝ)^(scaled u.z).length ≤ 1e17 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (scaled_len u a)).trans (by norm_num)
  rw [atom,pulse]
  simp only [ite_eq_left e,terms,E_eq]
  have F : target f u r x = (S:ℝ)/f.denom * eval (scaled u.z) (arg u (point r x)) := by
    rw [target,height,Data.denom,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [F]
  exact H.trans K

end

end Ruler170.Jets
#print axioms Ruler170.Jets.endpoint_bound
