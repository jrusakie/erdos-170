module

public import Ruler170.SpillBlend

/-! Los tres precios requieren sólo los dos extremos del parámetro de la forma. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes

variable {k : Tilt} {p : Profiles k} {u : Front} {x l r : ℝ}

def Far (u : Front) (p : Profiles k) : Prop :=
  ∀ t ∈ Icc (0.30:ℝ) 1,
    Shares.excess.price chosen (contours p u.b (u.third t) (u.fourth t)) ≤ Smoothed.fixedPrice

def Low (u : Front) (p : Profiles k) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) u.b,
    Shares.gap.price chosen (contours p u.b (u.first t) (u.second t)) ≤ Translation.price t

theorem remainder_valid {L : Signals} (h : Shares.Valid L) :
    Shares.Valid (remainder p L) := by
  have E : Signal direction := (scaled _ chosen.one).sub (scaled _ chosen.two)
  exact fun i ↦ (h i).sub (scaled _ E)

theorem blend_remainder (p : Profiles k) (x : ℝ) (F G : Signals) :
    remainder p (blend x F G) = blend x (remainder p F) (remainder p G) := by
  funext i t
  simp only [remainder,blend,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem blend_curve (p : Profiles k) (e : u.β = (1-x)*l+x*r) (t : ℝ) :
    curve u p t (trim u t) =
      blend x (curve (atBeta u l) p t (trim (atBeta u l) t))
        (curve (atBeta u r) p t (trim (atBeta u r) t)) := by
  have eq (a b c d : Test) : blend x a b - blend x c d = blend x (a-c) (b-d) := by
    unfold blend
    module
  rw [curve,blend_third e,blend_trim e,eq,blend_fourth e,blend_contours]
  rfl

theorem Close.blend_of (h : x ∈ Icc (0:ℝ) 1) (e : u.β = (1-x)*l+x*r)
    (a : Close (atBeta u l) p) (b : Close (atBeta u r) p) : Close u p := by
  intro t ht
  rw [blend_curve p e,blend_remainder]
  exact blend_power h (remainder_valid (contour_valid p _ _ _))
    (remainder_valid (contour_valid p _ _ _)) (a t ht) (b t ht)

theorem Far.blend_of (h : x ∈ Icc (0:ℝ) 1) (e : u.β = (1-x)*l+x*r)
    (a : Far (atBeta u l) p) (b : Far (atBeta u r) p) : Far u p := by
  intro t ht
  rw [blend_third e,blend_fourth e,blend_contours]
  exact blend_price h (contour_valid p _ _ _) (contour_valid p _ _ _)
    Shares.excess chosen (a t ht) (b t ht)

theorem Low.blend_of (h : x ∈ Icc (0:ℝ) 1) (e : u.β = (1-x)*l+x*r)
    (a : Low (atBeta u l) p) (b : Low (atBeta u r) p) : Low u p := by
  intro t ht
  rw [blend_first e,blend_second e,blend_contours]
  exact blend_price h (contour_valid p _ _ _) (contour_valid p _ _ _)
    Shares.gap chosen (a t ht) (b t ht)

def Edges (f : ℝ → Prop) : Prop := f (-0.004679) ∧ f 0.006212

theorem check_edges {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (s : Light k)
    (env : ∀ t ∈ Ioo (0:ℝ) u.b, Translation.Enclosure (fee u.V) t (u.gapValue k t))
    (lo : Edges fun a ↦ Low (atBeta u a) p)
    (hi : Edges fun a ↦ Close (atBeta u a) p ∧ Far (atBeta u a) p) :
    Checks u p chosen := by
  obtain ⟨x,h,e⟩ := split_beta d.limits
  exact check_fixed p d s env (Low.blend_of h e lo.1 lo.2)
    (Close.blend_of h e hi.1.1 hi.2.1) (Far.blend_of h e hi.1.2 hi.2.2)

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @blend_curve
#check @Close.blend_of
#check @Far.blend_of
#check @Low.blend_of
#check @check_edges
#print axioms blend_curve
#print axioms Close.blend_of
#print axioms Far.blend_of
#print axioms Low.blend_of
#print axioms check_edges
