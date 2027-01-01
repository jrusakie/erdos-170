module

public import Ruler170.RawPrimitive

/-! Cada contribución lineal se integra en la intersección exacta con una celda. -/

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

def denom : ℤ := 10^12
def ev (p : Vec) (x : ℝ) := Enclose.eval p x / (denom:ℝ)
def node (i : ℕ) := (1252*knot - 82*(B-knot)) + i*(B-knot)

theorem at_node (i : ℕ) : atN (node i) = Spectral.origin + (i:ℝ)*dx := by
  norm_num [atN,node,Spectral.origin,dx,meshN,knot,B,b₀]
  ring

theorem node_cell (i : Cell) : cell i = Ioo (atN (node i.val)) (atN (node (i.val+1))) := by
  simp only [Spectral.cell,at_node,Nat.cast_add,Nat.cast_one]

structure Slice where
  l : ℕ
  r : ℕ
  p : Vec

namespace Slice
def val (a : Slice) := (Ioo (atN a.l) (atN a.r)).indicator (ev a.p)
def amp (a : Slice) := partInt a.l a.r (product a.p a.p)
def band (a : Slice) (i : ℕ) := partInt (max (node i) a.l) (min (node (i+1)) a.r) a.p
def Valid (a : Slice) := a.p.length ≤ 10 ∧ (product a.p a.p).length ≤ 10

theorem regular (a : Slice) : Signal a.val := by
  have P : Signal ((Icc (atN a.l) (atN a.r)).indicator (ev a.p)) :=
    Shares.restricted ((poly_cont a.p).div_const _)
  let h := Branches.window (Ioo (atN a.l) (atN a.r)) measurableSet_Ioo
  convert Shares.times P (Borel.good h) using 1
  funext x
  by_cases e : x ∈ Ioo (atN a.l) (atN a.r)
  · simp [val,h,Branches.window,e, Ioo_subset_Icc_self e]
  simp [val,h,Branches.window,e]

theorem band_eq {a : Slice} (h : a.Valid) (i : Cell) :
    (∫ x in cell i, a.val x) = (a.band i.val : ℝ) / (unitN * (denom:ℝ)) := by
  have E : Monotone atN := fun _ _ e ↦
    div_le_div_of_nonneg_right (by exact_mod_cast e) mesh_pos.le
  rw [node_cell,val,setIntegral_indicator measurableSet_Ioo,Ioo_inter_Ioo,
    ← E.map_max,← E.map_min]
  simp only [ev,integral_div,partInt_eq _ _ _ h.1,band]
  ring

theorem amp_eq {a : Slice} (h : a.Valid) :
    Spectral.weight a.val = (a.amp:ℝ) / (unitN * (denom:ℝ)^2) := by
  have E (x : ℝ) : a.val x ^ 2 = (Ioo (atN a.l) (atN a.r)).indicator
      (fun z ↦ Enclose.eval (product a.p a.p) z / (denom:ℝ)^2) x := by
    by_cases v : x ∈ Ioo (atN a.l) (atN a.r)
    · rw [val,indicator_of_mem v,indicator_of_mem v,product_eval,ev,div_pow,sq]
    simp [val,v]
  simp only [Spectral.weight,E,integral_indicator measurableSet_Ioo,integral_div,
    partInt_eq _ _ _ h.2,amp]
  ring

end Slice

end RawPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @RawPrice.at_node
#check @RawPrice.Slice.regular
#check @RawPrice.Slice.band_eq
#check @RawPrice.Slice.amp_eq
#print axioms RawPrice.at_node
#print axioms RawPrice.Slice.regular
#print axioms RawPrice.Slice.band_eq
#print axioms RawPrice.Slice.amp_eq
