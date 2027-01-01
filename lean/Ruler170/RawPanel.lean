module

public import Ruler170.RawMargin

/-! Verificación de un tramo cerrado en el parámetro y unión en extremos comunes. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace RawPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice.Bundle

def Covers (s : Setup) (l r : ℕ) : Prop :=
  ∀ t ∈ Icc (site l) (site r), IntegrableOn (fun x ↦ s.target t x ^ 2) box ∧
    25 * (1.1 * area (s.target t) + 0.0000071) + fee (first s.high t) (last s.high t) ≤
      spare t ^ 2

def lowSetup : Setup := ⟨false,LowO.profile,LowI.profile,proxyU,proxyV⟩
def highSetup : Setup := ⟨true,HighO.profile,HighI.profile,proxyU,proxyV⟩

variable {s : Setup} {l r : ℕ}

theorem certify (a : Bool) (ps : Cells) (p : Vec) (lt : l < r)
    (e : enough l r a = true) (cover : linked s l r leftEdge ps = true)
    (eq : (cash s a (total s leftEdge ps)).test p = true)
    (pos : good (transform l r p).2 = true) : Covers s l r := by
  intro t ht
  obtain ⟨j,h⟩ := total_area cover ht
  refine ⟨j,sub_nonneg.mp ?_⟩
  have P := transformed lt pos ht
  rw [← Bundle.agree eq t,cash_eq s e ht h] at P
  exact nonneg_of_mul_nonneg_right P (mul_pos (mul_pos scale_pos mesh_pos) (by norm_num))

theorem Covers.join {m : ℕ} (a : Covers s l m) (b : Covers s m r) : Covers s l r := by
  intro t ht
  rcases le_total t (site m) with h|h
  · exact a t ⟨ht.1,h⟩
  exact b t ⟨h,ht.2⟩

theorem Covers.trial (h : Covers s 0 (2*knot)) :
    Trial s.high s.f.val s.g.val s.u.val s.v.val := by
  have q : site 0 = 0 := by simp [site]
  have e : site (2*knot) = b₀ := by norm_num [site,twice,knot,B,b₀]
  intro t ht
  exact h t (by rwa [q,e])

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.certify
#check @RawPrice.Covers.join
#check @RawPrice.Covers.trial
#print axioms RawPrice.certify
#print axioms RawPrice.Covers.join
#print axioms RawPrice.Covers.trial
