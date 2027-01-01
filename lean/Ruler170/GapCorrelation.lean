module

public import Ruler170.GapBefore

/-! Separación exacta de las dos correlaciones y del salto izquierdo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Gap

theorem slice_shift (r : X) (f : Test) (s t : ℝ) :
    (Borel.slice r (shift t f)).val s = (Borel.slice r f).val (s+t) := by
  have E : shift s (shift t f) = shift (s+t) f :=
    Subtype.ext (funext fun x ↦ congrArg f.val (sub_sub x s t))
  rw [← left_read,← left_read,E]

theorem slice_mean (μ : Measure ℝ) [IsFiniteMeasure μ] (r : X) (f : Test) (t : ℝ) :
    (Borel.slice r (mean μ f)).val t = ∫ s, (Borel.slice r f).val (s+t) ∂μ := by
  rw [← left_read,← Means.translate,mean,read_right,← read_left,evaluate]
  exact integral_congr_ae (ae_of_all _ fun s ↦ slice_shift r f s t)

theorem read_mean (μ : Measure ℝ) [IsFiniteMeasure μ] (r : X) (f : Test) :
    read (mean μ f) r = ∫ s, (Borel.slice r f).val s ∂μ := by
  rw [mean,read_right,← read_left,evaluate]

def step (b : ℝ) := Branches.window (Ici b) measurableSet_Ici

theorem rise_step (u : Front) {t : ℝ} (h : 0 ≤ t) :
    u.rise t = step u.b - shift t (step u.b) := by
  apply Subtype.ext
  funext x
  change (Ico u.b (u.b+t)).indicator (fun _ ↦ (1:ℝ)) x =
    (Ici u.b).indicator (fun _ ↦ (1:ℝ)) x - (Ici u.b).indicator (fun _ ↦ (1:ℝ)) (x-t)
  rcases lt_or_ge x u.b with l|l
  · rw [indicator_of_notMem (fun a ↦ l.not_ge a.1 : x ∉ Ico u.b (u.b+t)),
      indicator_of_notMem (show x ∉ Ici u.b by rw [mem_Ici]; linarith),
      indicator_of_notMem (show x-t ∉ Ici u.b by rw [mem_Ici]; linarith),sub_zero]
  rw [indicator_of_mem (show x ∈ Ici u.b from l)]
  rcases lt_or_ge x (u.b+t) with a|a
  · rw [indicator_of_mem (show x ∈ Ico u.b (u.b+t) from ⟨l,a⟩),
      indicator_of_notMem (show x-t ∉ Ici u.b by rw [mem_Ici]; linarith),sub_zero]
  rw [indicator_of_notMem (fun e ↦ e.2.not_ge a : x ∉ Ico u.b (u.b+t)),
    indicator_of_mem (show x-t ∈ Ici u.b by rw [mem_Ici]; linarith),sub_self]

def D (u : Front) : Test := Borel.slice u.ref u.adjusted
def R (u : Front) : Test := Borel.slice u.ref (u.adjusted - u.adjusted.val u.b • step u.b)

theorem corr_read (u : Front) (f : Test) (t : ℝ) :
    (Borel.slice u.ref f).val t = ∫ y, u.shape.val y * f.val (y-t) := by
  rw [← left_read,← ref_signed,signed_read]
  rfl

theorem rise_corr (u : Front) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (D u).val s - (D u).val (s+t) - u.adjusted.val u.b * (Borel.slice u.ref (u.rise t)).val s =
      (R u).val s - (R u).val (s+t) := by
  simp only [D,R,rise_step u ht,_root_.map_sub,(Borel.slice u.ref).map_smul,
    sub_val,scale_val,slice_shift]
  ring

theorem average_rise (u : Front) (k : Tilt) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s, (D u).val s ∂k.K) - (Borel.slice u.ref (mean k.K u.adjusted)).val t -
      u.adjusted.val u.b * read (mean k.K (u.rise t)) u.ref =
      ∫ s, (R u).val s - (R u).val (s+t) ∂k.K := by
  have i : Integrable (fun s ↦ (D u).val (s+t)) k.K :=
    ((Borel.good (D u)).comp (measurable_id.add measurable_const)).integrable _
  have j := (Borel.good (Borel.slice u.ref (u.rise t))).integrable k.K
  have b := (Borel.good (D u)).integrable k.K
  have l : Integrable (fun s ↦ (D u).val s - (D u).val (s+t)) k.K := b.sub i
  rw [slice_mean,read_mean,← show D u = Borel.slice u.ref u.adjusted from rfl,← integral_const_mul,← integral_sub b i,
    ← integral_sub l (j.const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun s ↦ rise_corr u s ht)

end Gap

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Gap.slice_mean
#check @Gap.rise_step
#check @Gap.rise_corr
#check @Gap.average_rise
#print axioms Gap.slice_mean
#print axioms Gap.rise_step
#print axioms Gap.rise_corr
#print axioms Gap.average_rise
