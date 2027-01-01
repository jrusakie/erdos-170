module

public import Ruler170.LaplaceView

/-!
# Separating the two factors at the first complex parameter

The data of the linear combination were proposed by laplace_bid.py.
All inequalities on the grid, both traces and all sources of the offer
are checked in the kernel.
-/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees
open Ruler170.Branches.Trees.Turn SparseRulers

def wide : Slice := ⟨9,1241,2820⟩
def firstLeaf : Leaf :=
  ⟨105500000000,
    [⟨⟨3,0,0⟩,0,-582037766664,80000239232,534100000000,587510000001,0,582037766664,80000239232,-71787570529,-89777679472⟩,
     ⟨⟨7,0,0⟩,0,126497966800,-34968488749,78900000000,131242260001,0,126497966800,34968488749,20066582748,-74643676570⟩,
     ⟨⟨8,0,0⟩,0,409237358613,-145176878324,297700000000,434225220001,0,409237358613,145176878324,28097193602,-186437420076⟩,
     ⟨⟨9,1241,2820⟩,663800000000,-294516485395,594886947102,-422723025778,663800000002,422724025778,665,1328,52931682649,76282505581⟩,
     ⟨⟨16,0,0⟩,0,81906102453,21517133398,71200000000,84685280001,0,81906102453,21517133398,-6085687869,-19095480140⟩,
     ⟨⟨22,0,0⟩,0,-19214301995,-12421551099,17900000000,22879780001,0,19214301995,12421551099,-589338899,-6721894801⟩,
     ⟨⟨33,0,0⟩,0,-854857345,965283005,1000000000,1289400001,0,854857345,965283005,-31718856,-383919235⟩],
    [⟨3,53700000000,81300000000,36190371647⟩,
     ⟨5,14300000000,28600000000,14300000000⟩,
     ⟨6,9900000000,16500000000,9900000000⟩,
     ⟨7,4900000000,7000000000,4900000000⟩,
     ⟨8,1200000000,1600000000,1239354670⟩,
     ⟨25,2500000000,2600000000,4031128874⟩,
     ⟨26,700000000,800000000,1206648250⟩],
    -1758680325,-472931678630⟩

def trialCode := plus (projCode data1.lx data1.ly 857000000000 (-514000000000) 11)
  (fun p ↦ Word.scale ((CosInt.S:ℤ)*(-442042235574)) (.below (20+p)))

theorem first_issued : firstLeaf.issue library.read [wide] 29637184530
    trialCode (flatPanel (.const 0)) = true := by decide +kernel

noncomputable section

def premises : Context := [wide.atom,wide.belt]

theorem limit1 : ‖point b1‖ ≤ (11:ℕ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,re_point,im_point]
  norm_num [D,b1]

theorem separator : Linear Even.chart premises
    (view (↑(857000000000:ℤ)) (↑(-514000000000:ℤ)) (point b1) continuous_id +
      ((↑(-442042235574:ℤ)):ℝ) • (left 0.1)) 0 (↑(29637184530:ℤ)) := by
  have t := valid ok1 data1_ok
  have d := view_minor continuous_id
    (proj_minor direct ok1 limit1 (by decide) 857000000000 (-514000000000) t.1 t.2.1)
  exact Leaf.issued shared Even.supplied (by simp [premises]) first_issued
    (d.add (Minor.window (-442042235574))) Minor.zero

variable {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664) (hL : LeftMass μ)
include hf hc hL

theorem wide_context : Assumptions μ (fold μ) premises := by
  obtain ⟨x,hx,t⟩ := RootArc.left_phase hf hc hL
  have s : phase μ (Even.angle wide.k) x := by
    rw [show Even.angle wide.k = RootArc.tone by norm_num [wide,Even.angle,RootArc.tone]]
    exact t
  have m : wide.arc.Contains x := by
    rw [Slice.contains (by decide)]
    norm_num [wide]
    constructor <;> linarith only [hx.1,hx.2]
  exact (cons _ _).mpr ⟨⟨x,s,m⟩,(cons _ _).mpr ⟨(Slice.initial Even.supplied
    (s := wide) (by decide) []).sound (frame _ hf hc) (nil _ _) (mem_ae_iff.mpr hf.1)
      (supported hf),nil _ _⟩⟩

theorem first_direction : 0.250658302317 ≤ plane 0.857 (-0.514) (P μ (point b1)) := by
  have h := separator.sound (frame _ hf hc) (wide_context hf hc hL)
    (mem_ae_iff.mpr hf.1) (supported hf)
  rw [map_zero,add_zero,map_add,map_smul,smul_eq_mul,view_P (mem_ae_iff.mpr hf.1),left_eval] at h
  unfold LeftMass at hL
  unfold plane at h ⊢
  push_cast at h
  linarith only [h,hL]

theorem first_separation : 0.25 ≤ ‖P μ (point b1)‖ := by
  have h := first_direction hf hc hL
  let z := P μ (point b1)
  have e : plane 0.857 (-0.514) z ≤ ‖z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Complex.sq_norm,Complex.normSq_apply]
    unfold plane
    linarith only [sq_nonneg (0.514*z.re+0.857*z.im),sq_nonneg z.re,sq_nonneg z.im]
  exact (show (0.25:ℝ) ≤ 0.250658302317 by norm_num).trans (h.trans e)

theorem first_right : ‖Q μ (point b1)‖ ≤ 0.01412 := by
  have h := mul_le_mul_of_nonneg_right (first_separation hf hc hL) (norm_nonneg (Q μ (point b1)))
  linarith only [h,first_product hf hc]

end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @first_direction
#check @first_right
#print axioms first_issued
#print axioms separator
#print axioms first_direction
#print axioms first_separation
#print axioms first_right
