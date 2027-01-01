module

public import Ruler170.EncloseModel

/-!
# Auxiliary polynomial used only to estimate oscillations
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable section

def coeff : List ℤ := [111008070135441, 94668400418894, -36879768030465,
  -15976563832516, 6100204569353, 1095575342738, -385040895143,
  442817927406, 152189288764, -921308452515, -573746135394,
  659521833459, 537984470485, -172810235254, -164260400829]

def M : ℤ := 10^14
def width : ℤ := (B:ℤ)-2*knot
def loc (x : ℝ) := (2*(B:ℝ)*x - B) / width
def poly (x : ℝ) := eval coeff (loc x) / M

def plug (a b : ℤ) : List ℤ → List ℤ
  | [] => []
  | c::t => comb (c*width^(t.length+1)) a b (plug a b t)

theorem sub_into (a b : ℤ) (x y : ℝ) (e : (a:ℝ)+b*x = (width:ℝ)*y) (z : List ℤ) :
    eval (plug a b z) x = (width:ℝ)^z.length * eval z y := by
  induction z with
  | nil => simp [eval,plug]
  | cons c t ih =>
    rw [plug,eval_comb,ih,e,eval,List.length_cons,Int.cast_mul,Int.cast_pow,pow_succ]
    ring

def weight : ℤ := M*width^coeff.length
def Delta (u : Panel) := add (mul weight (scaled u.z))
  (mul (-(D:ℤ)) (plug ((u.l:ℤ)+u.r-B) ((u.r:ℤ)-u.l) coeff))

def test (u : Panel) :=
  inspect u knot (B-knot) (Delta u) ((D:ℤ)*weight) ⟨-1,1⟩ 2

theorem width_pos : (0:ℝ) < width := by
  exact_mod_cast (show 0 < width by decide +kernel)

theorem weight_pos : (0:ℝ) < weight := by
  exact_mod_cast (show 0 < weight by decide +kernel)

theorem on_panel (u : Panel) (h : u.valid = true) (x : ℝ) :
    eval (Delta u) (arg u x) / (((D:ℤ)*weight:ℤ):ℝ) = height u x - poly x := by
  have P : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by decide +kernel)
  have L : (weight:ℝ) = M*(width:ℝ)^coeff.length := by
    rw [weight,Int.cast_mul,Int.cast_pow]
  have C : (0:ℝ) < M := by norm_num [M]
  have T : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast valid u h)
  have W := width_pos
  have e : (((u.l:ℤ)+u.r-B:ℤ):ℝ)+(((u.r:ℤ)-u.l:ℤ):ℝ)*arg u x = (width:ℝ)*loc x := by
    simp only [arg,loc,Int.cast_sub,Int.cast_add,Int.cast_natCast]
    field_simp
    ring
  rw [Delta,eval_add,eval_mul,eval_mul,sub_into _ _ _ _ e,
    Int.cast_neg,Int.cast_mul,Int.cast_natCast,L,height,poly]
  field_simp
  ring

end

end Ruler170.Enclose
#print axioms Ruler170.Enclose.on_panel
