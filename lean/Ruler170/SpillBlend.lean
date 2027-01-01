module

public import Ruler170.SpillConvex

/-! Dependencia afín de las cuatro pruebas de ventana, con sus saltos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

theorem blend_val (x : ℝ) (f g : Test) (z : ℝ) :
    (blend x f g).val z = (1-x)*f.val z + x*g.val z := rfl

theorem blend_filter (m : Factor) (x : ℝ) (f g : Test) :
    m.apply (blend x f g).val = blend x (m.apply f.val) (m.apply g.val) := by
  simp only [Factor.apply,← Switch.spread_eq,blend,Means.add,Means.smul]
  funext t
  change ((1-x)*(mean m.pos f).val t+x*(mean m.pos g).val t) -
    ((1-x)*(mean m.neg f).val t+x*(mean m.neg g).val t) =
    (1-x)*((mean m.pos f).val t-(mean m.neg f).val t) +
    x*((mean m.pos g).val t-(mean m.neg g).val t)
  ring

theorem blend_contours {k : Tilt} (p : Profiles k) (b x : ℝ) (f g v w : Test) :
    contours p b (blend x f g) (blend x v w) =
      blend x (contours p b f v) (contours p b g w) := by
  funext i t
  simp only [contours,Pi.add_apply,blend_filter]
  simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def atBeta (u : Front) (a : ℝ) : Front := {u with β := a}

theorem split_beta {a : ℝ} (h : a ∈ Icc (-0.004679:ℝ) 0.006212) :
    ∃ x ∈ Icc (0:ℝ) 1, a = (1-x)*(-0.004679)+x*0.006212 := by
  refine ⟨(1000000*a+4679)/10891,⟨?_,?_⟩,?_⟩ <;> linarith only [h.1,h.2]

variable {u : Front} {x l r : ℝ} (e : u.β = (1-x)*l+x*r)
include e

theorem blend_shape :
    u.shape = blend x (atBeta u l).shape (atBeta u r).shape := by
  apply Subtype.ext
  funext z
  change u.h z + u.β*u.p z = (1-x)*(u.h z+l*u.p z)+x*(u.h z+r*u.p z)
  rw [e]
  ring

theorem blend_adjusted :
    u.adjusted = blend x (atBeta u l).adjusted (atBeta u r).adjusted := by
  unfold Front.adjusted
  simp only [atBeta,blend,e,smul_sub,smul_smul,add_smul]
  module

theorem blend_first (t : ℝ) :
    u.first t = blend x ((atBeta u l).first t) ((atBeta u r).first t) := by
  unfold Front.first
  rw [blend_adjusted e,blend_val]
  simp only [blend,Means.add,Means.smul,map_add,map_smul,atBeta,Front.rise]
  module

theorem blend_second (t : ℝ) :
    u.second t = blend x ((atBeta u l).second t) ((atBeta u r).second t) := by
  unfold Front.second
  rw [blend_shape e,blend_val]
  simp only [blend,Means.add,Means.smul,map_add,map_smul,atBeta]
  module

theorem blend_third (t : ℝ) :
    u.third t = blend x ((atBeta u l).third t) ((atBeta u r).third t) := by
  unfold Front.third
  simp only [blend,atBeta,Front.m,e]
  module

theorem blend_fourth (t : ℝ) :
    u.fourth t = blend x ((atBeta u l).fourth t) ((atBeta u r).fourth t) := by
  unfold Front.fourth mirrorAt
  have R (f g : Test) : rev (blend x f g) = blend x (rev f) (rev g) := rfl
  rw [blend_shape e,R]
  simp only [blend,map_add,map_smul]
  module

theorem blend_trim (t : ℝ) :
    trim u t = blend x (trim (atBeta u l) t) (trim (atBeta u r) t) := by
  apply Subtype.ext
  funext z
  rw [blend_val]
  by_cases a : z ∈ Ico (u.b-0.11) u.b
  · rw [trim_on t a,blend_third e,blend_val,
      trim_on (u := atBeta u l) t a,trim_on (u := atBeta u r) t a]
  rw [trim_off t a,trim_off (u := atBeta u l) t a,trim_off (u := atBeta u r) t a]
  ring

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @blend_contours
#check @split_beta
#check @blend_first
#check @blend_second
#check @blend_fourth
#check @blend_trim
#print axioms blend_contours
#print axioms split_beta
#print axioms blend_first
#print axioms blend_second
#print axioms blend_fourth
#print axioms blend_trim
