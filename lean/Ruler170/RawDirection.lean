module

public import Ruler170.RawPartners

/-! Tres piezas con extremos abiertos y un único producto por pieza. -/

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

def k1 := 1252*knot
def k2 := 2*k1
def k3 := meshN-k1

theorem k1_eq : atN k1 = b₀ := by norm_num [atN,k1,knot,meshN,B,b₀]
theorem k2_eq : atN k2 = 2*b₀ := by norm_num [atN,k2,k1,knot,meshN,B,b₀]
theorem k3_eq : atN k3 = 1-b₀ := by norm_num [atN,k3,k1,knot,meshN,B,b₀]
theorem top_eq : atN meshN = 1 := div_self mesh_pos.ne'

structure Triple where
  a : Vec
  b : Vec
  c : Vec

namespace Triple

def left (d : Triple) : Slice := ⟨k1,k2,d.a⟩
def mid (d : Triple) : Slice := ⟨k2,k3,d.b⟩
def right (d : Triple) : Slice := ⟨k3,meshN,d.c⟩
def val (d : Triple) := d.left.val + d.mid.val + d.right.val
def valid (d : Triple) : Prop := d.left.Valid ∧ d.mid.Valid ∧ d.right.Valid
def amp (d : Triple) := d.left.amp + d.mid.amp + d.right.amp
def partner (d : Triple) (w : ℕ) := d.left.partner w + d.mid.partner w + d.right.partner w

theorem regular (d : Triple) : Signal d.val :=
  Shares.plus (Shares.plus d.left.regular d.mid.regular) d.right.regular

theorem expand (d : Triple) (x : ℝ) :
    d.val x = (Ioo b₀ (2*b₀)).indicator (ev d.a) x +
      (Ioo (2*b₀) (1-b₀)).indicator (ev d.b) x +
      (Ioo (1-b₀) 1).indicator (ev d.c) x := by
  simp only [val,left,mid,right,Pi.add_apply,Slice.val,k1_eq,k2_eq,k3_eq,top_eq]

theorem inside (d : Triple) : Inside d.val := by
  intro x hx
  have B : b₀ ∈ Icc (0:ℝ) 0.17 := by norm_num [b₀]
  have A : x ∉ Ioo b₀ (2*b₀) := fun h ↦ hx ⟨h.1,by linarith only [B.2,h.2]⟩
  have E : x ∉ Ioo (2*b₀) (1-b₀) := fun h ↦
    hx ⟨by linarith only [B.1,h.1],by linarith only [B.1,h.2]⟩
  have F : x ∉ Ioo (1-b₀) 1 := fun h ↦ hx ⟨by linarith only [B.2,h.1],h.2⟩
  simp [expand,A,E,F]

variable {d : Triple}
theorem energy (h : d.valid) :
    Spectral.weight d.val = (d.amp:ℝ) / (unitN * (denom:ℝ)^2) := by
  have H (x : ℝ) : (d.left.val + d.mid.val) x = 0 ∨ d.right.val x = 0 := by
    rcases d.left.separate d.right (show k2 ≤ k3 by decide +kernel) x with z|e
    · rcases d.mid.separate d.right le_rfl x with y|e
      · exact .inl (by simp [z,y])
      exact .inr e
    exact .inr e
  rw [val,disjoint_pair (Shares.plus d.left.regular d.mid.regular) d.right.regular H,
    disjoint_pair d.left.regular d.mid.regular (d.left.separate d.mid le_rfl),
    Slice.amp_eq h.1,Slice.amp_eq h.2.1,Slice.amp_eq h.2.2,amp,Int.cast_add,Int.cast_add,
    add_div,add_div]

theorem inner (h : d.valid) (w r : ℕ) :
    dot d.val (√dx • Forms.step (coordinates w r)) =
      (d.partner w:ℝ) / (unitN * (denom:ℝ) * 2^r) := by
  have P := scaled (√dx) (Forms.step_frame (coordinates w r)).signal
  rw [val,Shares.symm,dot_add P (Shares.plus d.left.regular d.mid.regular) d.right.regular,
    dot_add P d.left.regular d.mid.regular,Shares.symm _ d.left.val,Shares.symm _ d.mid.val,
    Shares.symm _ d.right.val,Slice.partner_eq h.1,Slice.partner_eq h.2.1,Slice.partner_eq h.2.2,
    partner,Int.cast_add,Int.cast_add,add_div,add_div]

end Triple

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.Triple.expand
#check @RawPrice.Triple.inside
#check @RawPrice.Triple.energy
#check @RawPrice.Triple.inner
#print axioms RawPrice.Triple.expand
#print axioms RawPrice.Triple.inside
#print axioms RawPrice.Triple.energy
#print axioms RawPrice.Triple.inner
