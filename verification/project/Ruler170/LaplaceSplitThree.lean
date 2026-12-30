module

public import Ruler170.LaplaceThird

/-! Successive linear bounds at the same complex point. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn SparseRulers

def thirdStartLeaf : Leaf :=
  ⟨50300000000,
    [⟨⟨3,0,0⟩,0,-1017305490769,177343880851,938600000000,1032647720002,0,1017305490769,177343880851,-126155801720,-157873953667⟩,
     ⟨⟨4,0,0⟩,0,9421093230,495883234226,5102600000000,495972720000,0,9421093230,495883234226,-2216912618076,2204860480980⟩],
    [⟨3,321000000000,283500000000,165230293832⟩,
     ⟨18,60200000000,61100000000,81368273915⟩,
     ⟨19,37100000000,36400000000,50654081770⟩],
    -9652283362,-5991255272296⟩

def thirdStartCode :=
  (plus (plus (plus (projCode data3.lx data3.ly 702500000000 (-711700000000) 24)
    (projCode data1.rx data1.ry 249219504537 (-1551780794835) 11))
    (projCode data2.rx data2.ry 1038148142757 382980375902 18))
    (leftCode (-271205909864)))

theorem thirdStart_issued : thirdStartLeaf.issue library.read [] (-64556786502)
    thirdStartCode (flatPanel (.const 0)) = true := by decide +kernel

def thirdBoostLeaf : Leaf :=
  ⟨107200000000,
    [⟨⟨3,0,0⟩,0,-1023925910332,194578499977,947500000000,1042250000002,0,1023925910332,194578499977,-127352037214,-159266712787⟩,
     ⟨⟨4,0,0⟩,0,7996648157,420906964245,4331100000000,420982920000,0,7996648157,420906964245,-1881721130433,1871491245477⟩,
     ⟨⟨32,0,0⟩,0,-31519278257,13526952748,27400000000,34299320001,0,31519278257,13526952748,-1499540710,-9234431485⟩],
    [⟨3,260300000000,284500000000,149052356573⟩,
     ⟨19,2100000000,2100000000,2894650237⟩],
    -9539150962,-5199217554065⟩

def thirdBoostCode :=
  (plus (plus (plus (plus (projCode data3.lx data3.ly 702500000000 (-711700000000) 24)
    (projCode data1.rx data1.ry 90074415679 (-1482130867857) 11))
    (projCode data2.rx data2.ry 942753442208 54351946095 18))
    (projCode data3.rx data3.ry 267624749504 0 24))
    (leftCode (-191359439562)))

theorem thirdBoost_issued : thirdBoostLeaf.issue library.read [] 44648192985
    thirdBoostCode (flatPanel (.const 0)) = true := by decide +kernel

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
include hf hc hL

theorem thirdStart_price : 0.026 ≤ plane 0.7025 (-0.7117) (P μ (point b3)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have v := ((((Quote.front Laplace.ok3 (valid Laplace.ok3 data3_ok) limit3 (by decide) t 702500000000 (-711700000000)).add
    (Quote.box Laplace.ok1 (valid Laplace.ok1 data1_ok) limit1 (by decide) t 249219504537 (-1551780794835) (first_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok2 (valid Laplace.ok2 data2_ok) limit2 (by decide) t 1038148142757 382980375902 (second_split hf hc hL).2.le)).add
    (Quote.start hL (w := (-271205909864)) (by decide)))
  have k := quoted hf hc (nil _ _) (path := []) (by simp) thirdStart_issued v Quote.zero
  norm_num [plane] at k ⊢
  linarith only [k]

theorem thirdBoost_price : 0.1053 ≤ plane 0.7025 (-0.7117) (P μ (point b3)) + 0.267624749504*‖Q μ (point b3)‖ := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have v := (((((Quote.front Laplace.ok3 (valid Laplace.ok3 data3_ok) limit3 (by decide) t 702500000000 (-711700000000)).add
    (Quote.box Laplace.ok1 (valid Laplace.ok1 data1_ok) limit1 (by decide) t 90074415679 (-1482130867857) (first_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok2 (valid Laplace.ok2 data2_ok) limit2 (by decide) t 942753442208 54351946095 (second_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok3 (valid Laplace.ok3 data3_ok) limit3 (by decide) t 267624749504 0 (le_refl _))).add
    (Quote.start hL (w := (-191359439562)) (by decide)))
  have k := quoted hf hc (nil _ _) (path := []) (by simp) thirdBoost_issued v Quote.zero
  norm_num [plane] at k ⊢
  linarith only [k]

theorem third_split : 0.1747 < ‖P μ (point b3)‖ ∧ ‖Q μ (point b3)‖ < 0.0399 := by
  have t := plane_bound (X := 0.7025) (Y := -0.7117) (M := 1.001)
    (by norm_num) (by norm_num) (P μ (point b3))
  have g : 0.0259 ≤ ‖P μ (point b3)‖ := by linarith only [t,thirdStart_price hf hc hL]
  have h : 0.105 ≤ ‖P μ (point b3)‖ + 0.268*‖Q μ (point b3)‖ := by
    linarith only [t,thirdBoost_price hf hc hL,norm_nonneg (Q μ (point b3))]
  have j : ‖P μ (point b3)‖ * (0.268*‖Q μ (point b3)‖) ≤ 0.268*0.00696 := by
    linarith only [product3 hf hc]
  have i := choose_large h j (by norm_num) (by norm_num) g
  have u := choose_large (third_sum hf hc) (product3 hf hc) (q := 0.0399)
    (by norm_num) (by norm_num) (le_trans (by norm_num) i.1.le)
  exact ⟨by linarith only [u.1],u.2⟩

end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#print axioms thirdStart_issued
#print axioms thirdBoost_issued
#check @third_split
#print axioms third_split
