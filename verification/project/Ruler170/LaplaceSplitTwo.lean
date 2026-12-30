module

public import Ruler170.LaplaceQuote

/-!
# A second oriented factor without any additional angular partition

The certificate proposed by laplace_chain.py uses only three Fourier
modes, five end windows and the bound on the first right factor.
-/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn SparseRulers

def secondLeaf : Leaf :=
  ⟨0,
    [⟨⟨3,0,0⟩,0,-606770769113,88908921098,557500000000,613250000001,0,606770769113,88908921098,-74932729020,-93711020981⟩,
     ⟨⟨4,0,0⟩,0,15304252984,267282207116,2760000000000,267720000001,0,15304252984,267282207116,-1199129625267,1192637415266⟩,
     ⟨⟨19,0,0⟩,0,28900823328,-491361332,20500000000,28905000000,0,28900823328,491361332,1158630267,-11347642767⟩],
    [⟨2,4700000000,5200000000,2210882176⟩,
     ⟨3,2000000000,1400000000,916515138⟩,
     ⟨13,9900000000,16500000000,14572405429⟩,
     ⟨14,500000000,800000000,748331477⟩,
     ⟨25,9500000000,8700000000,14374456511⟩],
    -67496136583,-3338223118858⟩

def secondCode := plus (plus
  (projCode data2.lx data2.ly 689800000000 (-724000000000) 18)
  (projCode data1.rx data1.ry 424807640476 (-80937309456) 11))
  (leftCode (-942614914205))

theorem second_issued : secondLeaf.issue library.read [] (-443019207292)
    secondCode (flatPanel (.const 0)) = true := by decide +kernel

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
include hf hc hL

theorem second_direction :
    0.023382523795 ≤ plane 0.6898 (-0.724) (P μ (point b2)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have f := Quote.front ok2 (valid ok2 data2_ok) limit2 (by decide)
    t 689800000000 (-724000000000)
  have g := Quote.box ok1 (valid ok1 data1_ok) limit1 (by decide)
    t 424807640476 (-80937309456) (first_split hf hc hL).2.le
  have w := Quote.start hL (w := -942614914205) (by decide)
  have k := quoted hf hc (nil _ _) (path := []) (by simp) second_issued
    ((f.add g).add w) Quote.zero
  norm_num [plane] at k ⊢
  linarith only [k]

theorem second_split :
    0.2724 < ‖P μ (point b2)‖ ∧ ‖Q μ (point b2)‖ < 0.0194 := by
  apply second_alternative hf hc
  have e := (second_direction hf hc hL).trans (plane_bound (M := 1.0001)
    (by norm_num) (by norm_num) _)
  linarith only [e]

end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @second_direction
#check @second_split
#print axioms second_issued
#print axioms second_direction
#print axioms second_split
