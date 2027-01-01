module

public import Ruler170.SplineFront22

/-! Mejora de la cuarta proyección en la segunda franja de 18. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra

def westShift : Ticket :=
  ⟨⟨21224117122,
    [⟨⟨3,0,0⟩,0,-893323099768,241829552412,842300471363,925477008358,0,893323099768,241829552412,-113212328205,-141004463225⟩,
     ⟨⟨4,0,0⟩,0,180156534710,860034259751,11879244657819,878700918939,0,180156534710,860034259751,-5161142824272,5144893573431⟩,
     ⟨⟨18,2600,3200⟩,1231555414067,-1195788785123,294648806711,-823683706676,1231555414069,823683718991,1233,2464,-79846647722,499771051818⟩,
     ⟨⟨32,0,0⟩,0,12175098624,-64245851410,58041754865,65389314494,0,12175098624,64245851410,-3176495413,-15240256716⟩,
     ⟨⟨33,0,0⟩,0,-258595952,-9463748132,8162484993,9467280527,0,258595952,9463748132,-258904687,-2486258112⟩],
    [⟨2,44616067202,126605069880,33611368034⟩,
     ⟨4,2067566451,8495150386,2650606567⟩,
     ⟨9,235780882,432372343,302903646⟩,
     ⟨13,81362263,103292826,104524540⟩],
    -1289241250,-11942935203049⟩,
   ⟨⟨-953442213636,-1995324803296⟩,⟨3068038755631,-562502229334⟩,⟨-364682213511,-131258364803⟩,⟨203226664703,-21516072409⟩,0⟩,
   [],398337565621⟩

theorem westShift_ok : Spline.pays westShift [⟨18,2600,3200⟩] 455 2914000000000000
    (aim b4 data4 795400000000 (-606100000000)) Spline.nilTrack 4 = true := by decide +kernel

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)

include hf hc hL

theorem shift_split (h : Land μ ⟨18,2600,3200⟩) :
    0.291 ≤ ‖P μ (point b4)‖ ∧ ‖Q μ (point b4)‖ ≤ 0.0297 := by
  have p := Spline.gain hf hc hL (w := westShift) (west hf hc hL h (by decide)) h.only
    trivial (aim_twin hf Laplace.ok4 (Laplace.valid Laplace.ok4 data4_ok)
      795400000000 (-606100000000)) westShift_ok
  norm_num only [Int.cast_neg,Int.cast_ofNat] at p
  have c := plane_bound (X := 795400000000) (Y := -606100000000) (M := 1001000000000)
    (by norm_num) (by norm_num) (P μ (point b4))
  have u : 0.291 ≤ ‖P μ (point b4)‖ := by linarith only [c,p]
  have z := (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans (product4 hf hc)
  exact ⟨u,by linarith only [z]⟩

theorem shift_radius {l h : ℕ} (e : Land μ ⟨18,l,h⟩)
    (s : 2600 ≤ l ∧ l ≤ h ∧ h ≤ 3200) :
    ‖Q μ (point b4)‖ ≤ ((297:ℤ):ℝ)/10000 := by
  have k := shift_split hf hc hL (widen e s.2.1 s.1 s.2.2)
  exact k.2.trans (by norm_num)

end
end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @shift_split
#print axioms westShift_ok
#print axioms shift_split
#print axioms shift_radius
