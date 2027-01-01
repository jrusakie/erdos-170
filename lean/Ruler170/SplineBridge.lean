module

public import Ruler170.SplineEdge

/-! Mejora de la cuarta cota por una proyección directa de P en el arco pendiente. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra
open Ruler170.Branches.Trees.Turn.Spline

def bridge : Ticket :=
  ⟨⟨17273716847403,
    [⟨⟨3,0,0⟩,0,-1010684550104,229772230960,943385552025,1036474089372,0,1010684550104,229772230960,-126799020506,-157888013240⟩,
     ⟨⟨4,0,0⟩,0,199005034385,1137680374779,17357968791271,1154954388220,0,199005034385,1137680374779,-7541469062349,7522257142237⟩,
     ⟨⟨18,3200,3500⟩,1568125287892,-1534193688889,-324448213888,-1085492094147,1568125287891,1085492109828,1569,3137,-105225955235,658623596668⟩,
     ⟨⟨33,0,0⟩,0,38506039374,-53840196244,57603296862,66192762444,0,38506039374,53840196244,-1827110691,-17188648991⟩],
    [⟨2,31199392409,71402057192,21107822252⟩,
     ⟨4,1367090265,5709904307,1767026269⟩,
     ⟨9,254594583,468999477,327817409⟩],
    -53941625006357,-25219153⟩,
   ⟨⟨-814682912015,-2421341526953⟩,⟨3338713992001,537212097504⟩,⟨-189167892646,-743277800362⟩,⟨343351223828,82298838186⟩,0⟩,
   [],444830600264⟩

def aim (b : Gaussian) (t : Ruler170.Harmonic.Laplace.Trace) (X Y : ℤ) :=
  dampCode b t.lx t.ly X Y

theorem bridge_ok : Spline.issue bridge.core [⟨18,3200,3500⟩] bridge.gross
    ((four bridge.tax).add (aim b4 data4 430500000000 (-902600000000)))
    (nilTrack.add nilTrack) 4 = true := by decide +kernel

theorem bridge_net : rateCost bridge.tax 659 + 10000*300400000000 ≤ 10000*bridge.gross :=
  by decide +kernel

noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem aim_twin {b : Gaussian} {t : Ruler170.Harmonic.Laplace.Trace}
    (f : Feasible μ) (a : Allowed b) (v : t.Valid b) (X Y : ℤ) :
    Twin μ (aim b t X Y) nilTrack (plane X Y (P μ (point b))) := by
  apply Twin.on_left (direct_under a v X Y)
  rw [view_P (mem_ae_iff.mpr f.1)]

variable (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
include hf hc hL

theorem bridge_split (h : Land μ ⟨18,3200,3500⟩) :
    0.30 ≤ ‖P μ (point b4)‖ ∧ ‖Q μ (point b4)‖ ≤ 0.0288 := by
  have t := (four_cost hf hc hL bridge.tax (both hf hc hL)).add
    (aim_twin hf Laplace.ok4 (Laplace.valid Laplace.ok4 data4_ok) 430500000000 (-902600000000))
  have p := Twin.charge hf hc h.only t bridge_ok
  have e : (rateCost bridge.tax 659:ℝ) + 10000*300400000000 ≤ 10000*(bridge.gross:ℝ) := by
    exact_mod_cast bridge_net
  rw [show bridge.tax.w = 0 from rfl, Int.cast_zero,zero_mul,add_zero] at p
  norm_num only [Int.cast_neg,Int.cast_ofNat] at p
  have c := plane_bound (X := 430500000000) (Y := -902600000000) (M := 1001000000000)
    (by norm_num) (by norm_num) (P μ (point b4))
  have u : 0.30 ≤ ‖P μ (point b4)‖ := by linarith only [c,p,e]
  have z := (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans (product4 hf hc)
  exact ⟨u,by linarith only [z]⟩

theorem core_radius {l h : ℕ} (e : Land μ ⟨18,l,h⟩)
    (s : 3200 ≤ l ∧ l ≤ h ∧ h ≤ 3500) :
    ‖Q μ (point b4)‖ ≤ ((288:ℤ):ℝ)/10000 := by
  have k := bridge_split hf hc hL (widen e s.2.1 s.1 s.2.2)
  exact k.2.trans (by norm_num)

end
end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @bridge_split
#print axioms bridge_ok
#print axioms bridge_net
#print axioms bridge_split
#print axioms core_radius
