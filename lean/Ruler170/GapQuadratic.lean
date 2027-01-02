module

public import Ruler170.GapApprox

/-! Tres coeficientes de Bernstein para cada correlación de la ventana. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

/-- Control interior, que difiere del valor en el punto medio. -/
def mid (f : ℝ → ℝ → ℝ) (l r : ℝ) (t : ℝ) :=
  2*f ((l+r)/2) t - (f l t+f r t)/2

def quadratic (f : ℝ → ℝ → ℝ) (x l r : ℝ) :=
  blend x (blend x (f l) (mid f l r)) (blend x (mid f l r) (f r))

def profile (u : Front) (f g : Test) (z : ℝ) :=
  (Borel.slice (u.H+z • u.P) (f-z • g)).val

theorem interpolate (u : Front) (f g : Test) (x l r : ℝ) :
    profile u f g ((1-x)*l+x*r) = quadratic (profile u f g) x l r := by
  funext t
  simp only [profile,quadratic,mid,blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    slice_add,slice_smul,_root_.map_sub,map_smul,add_val,sub_val,scale_val]
  ring

def off (b : ℝ) (f : Test) := f - f.val b • step b

theorem off_sub (b : ℝ) (f g : Test) (z : ℝ) :
    off b (f-z • g) = off b f - z • off b g := by
  unfold off
  rw [sub_val,scale_val]
  module

theorem interpolate_D {u : Front} {x l r : ℝ} (e : u.β = (1-x)*l+x*r) :
    (D u).val = quadratic (fun y ↦ (D (clear u y)).val) x l r := by
  change profile u u.W u.Y u.β = quadratic (profile u u.W u.Y) x l r
  rw [e,interpolate]

theorem profile_R (u : Front) :
    (R u).val = profile u (off u.b u.W) (off u.b u.Y) u.β := by
  change (Borel.slice u.ref (off u.b (u.W-u.β • u.Y))).val = _
  rw [off_sub]
  rfl

theorem interpolate_R {u : Front} {x l r : ℝ} (e : u.β = (1-x)*l+x*r) :
    (R u).val = quadratic (fun y ↦ (R (clear u y)).val) x l r := by
  simp only [profile_R]
  rw [e,interpolate]
  rfl

theorem Curves.combine {f g : ℝ → ℝ → ℝ} {x l r : ℝ}
    (a : Curves (f l) (g l)) (b : Curves (mid f l r) (mid g l r))
    (c : Curves (f r) (g r)) (h : x ∈ Icc (0:ℝ) 1) :
    Curves (quadratic f x l r) (quadratic g x l r) :=
  (a.blend b h).blend (b.blend c h) h

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.interpolate
#check @Gap.interpolate_D
#check @Gap.interpolate_R
#check @Gap.Curves.combine
#print axioms Gap.interpolate
#print axioms Gap.interpolate_D
#print axioms Gap.interpolate_R
#print axioms Gap.Curves.combine
