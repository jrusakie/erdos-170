module

public import Ruler170.SmoothRadius

/-! La parte sin suavizar y las segundas diferencias con el mismo recorte. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Smooth
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

def lo (b w : ℝ) := (Icc (b-w) (1+w)).indicator (fun z ↦ (√(Borel.weight b z))⁻¹)
def hi (b w : ℝ) := (Icc (b-w) (1+w)).indicator (fun z ↦ √(Borel.weight b z))

def screen (b w : ℝ) (f g : Test) (x : ℝ) :=
  lo b w x * f.val x + hi b w x * g.val x

def zig (f : Test) (s : ℝ) := shift (-s) f + shift s f - (2:ℝ) • f
def probe (b w : ℝ) (f g : Test) (s : ℝ) := screen b w (zig f s) (zig g s)

theorem zig_val (f : Test) (s x : ℝ) : (zig f s).val x = Shift.second f.val x s := by
  change f.val (x- -s) + f.val (x-s) - 2*f.val x = _
  rw [sub_neg_eq_add,Shift.second]

theorem lo_ok (b w : ℝ) : Signal (lo b w) := by
  have E : Continuous fun z ↦ √(Borel.weight b z) := by unfold Borel.weight; fun_prop
  exact restricted (E.inv₀ (fun t ↦ (sqrt_pos_of_pos (weight_pos _ t)).ne'))

theorem hi_ok (b w : ℝ) : Signal (hi b w) := by
  exact restricted (show Continuous fun z ↦ √(Borel.weight b z) by unfold Borel.weight; fun_prop)

theorem screen_ok (b w : ℝ) (f g : Test) : Signal (screen b w f g) :=
  Shares.plus (times (lo_ok b w) (Borel.good f)) (times (hi_ok b w) (Borel.good g))

theorem dual {h : ℝ → ℝ} (a : Signal h) (b w : ℝ) :
    ∃ r t : X, ∀ f g : Test, dot h (screen b w f g) = read f r + read g t := by
  refine ⟨signed _ (Shares.prod a (lo_ok b w)),signed _ (Shares.prod a (hi_ok b w)),?_⟩
  intro f g
  rw [signed_read,signed_read,← integral_add (Borel.product (Shares.prod a (lo_ok b w)) f)
    (Borel.product (Shares.prod a (hi_ok b w)) g)]
  unfold dot screen
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

def mix (m : Factor) (f : Test) := mean m.pos f - mean m.neg f - net m • f

variable {k : Tilt} (p : Profiles k)

def plain (b : ℝ) (f g : Test) : Signals :=
  fun i ↦ net (p.N i) • screen b p.width f g

theorem plain_ok (b : ℝ) (f g : Test) : Shares.Valid (plain p b f g) :=
  fun _ ↦ scaled _ (screen_ok _ _ _ _)

theorem plain_price (b : ℝ) (f g : Test) :
    Shares.gap.price chosen (plain p b f g) =
      Shares.gap.cost chosen (screen b p.width f g) := by
  simp only [Share.price,plain,Share.cost_scale,← Finset.sum_mul,net_squares,one_mul]

theorem error_eq (b : ℝ) (f g : Test) (i : Fin 2) :
    (contours p b f g - plain p b f g) i =
      screen b p.width (mix (p.N i) f) (mix (p.N i) g) := by
  funext x
  simp only [contours,plain,screen,lo,hi,mix,sub_val,scale_val,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Factor.apply,Switch.spread_eq]
  ring

end Smooth

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Smooth.dual
#check @Smooth.plain_price
#check @Smooth.error_eq
#print axioms Smooth.dual
#print axioms Smooth.plain_price
#print axioms Smooth.error_eq
