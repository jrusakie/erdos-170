module

public import Ruler170.ShareBrackets

/-!
# Which endpoint belongs to each jump

The lower jump uses [b,b+t). The upper jump uses (1-t,1].
These conventions also apply when the smoothing law is a point mass.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable (s : Setting) (k : Tilt) (t : ℝ)

def front := Branches.window (Ico s.b (s.b+t)) measurableSet_Ico
def backTest := Branches.right t
def rise := mean k.K (front s t)

theorem probability (r : ℝ) :
    (rise s k t).val r = k.K.real (Ioc (r-s.b-t) (r-s.b)) := by
  have E : (fun z ↦ (front s t).val (r-z)) =
      (Ioc (r-s.b-t) (r-s.b)).indicator (fun _ ↦ (1:ℝ)) := by
    funext z
    have e : r-z ∈ Ico s.b (s.b+t) ↔ z ∈ Ioc (r-s.b-t) (r-s.b) := by
      simp only [mem_Ico,mem_Ioc]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    change (Ico s.b (s.b+t)).indicator (fun _ ↦ (1:ℝ)) (r-z) = _
    simp only [indicator,e]
  rw [rise,mean_apply,E]
  exact integral_indicator_one measurableSet_Ioc

theorem front_bound :
    -read (rise s k t) (s.H+s.β • s.P) ≤ read (rise s k t) s.R := by
  have e : 0 ≤ read (rise s k t) s.U := by
    rw [Setting.U,(read _).map_smul,smul_eq_mul,evaluate]
    exact mul_nonneg (div_nonneg zero_le_one s.small.le)
      (integral_nonneg (fun r ↦ by rw [probability]; exact measureReal_nonneg))
  rw [s.deviation,_root_.map_sub (read _) s.U (s.H+s.β • s.P)]
  linarith only [e]

theorem back_bound : dot (mean k.H s.sourceTest).val (backTest t).val ≤
    dot (upperPhi s k).val (backTest t).val := by
  refine integral_mono (Borel.product (linear_int k s) (backTest t))
    (Borel.product (upper_int s k) (backTest t)) fun r ↦ ?_
  apply mul_le_mul_of_nonneg_right (phi s k _).2
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

variable {s : Setting} (w : Corners s)

def cutLeft := gapLeft w t - (adjusted w).val s.b • front s t
def cutRight (s : Setting) (t : ℝ) :=
  gapRight t s + (shape s).val 1 • backTest t

def frontCost := (adjusted w).val s.b * read (rise s k t) (s.H+s.β • s.P)
def backCost (s : Setting) (k : Tilt) (t : ℝ) :=
  (shape s).val 1 * dot (upperPhi s k).val (backTest t).val

theorem jump_left (d : Localization.Data s.a s.b s.μ) :
    read (mean k.K (cutLeft t w)) s.R - frontCost k t w ≤
      read (mean k.K (gapLeft w t)) s.R := by
  rw [cutLeft,Means.sub,Means.smul,read_sub,read_smul,frontCost]
  have e := mul_le_mul_of_nonneg_left (front_bound s k t) (start_pos w d)
  unfold rise at e ⊢
  linarith only [e]

theorem jump_right (s : Setting) (d : Localization.Data s.a s.b s.μ)
    (l : 0.62660077360 ≤ s.a) :
    dot (mean k.H s.sourceTest).val (cutRight s t).val - backCost s k t ≤
      dot (mean k.H s.sourceTest).val (gapRight t s).val := by
  rw [cutRight,add_test _ _ _ (linear_int k s),backCost]
  have a : ((shape s).val 1 • backTest t).val = (shape s).val 1 • (backTest t).val := rfl
  rw [a,dot_mul]
  linarith only [mul_le_mul_of_nonneg_left (back_bound s k t) (end_pos s d l)]

end Ruler170.Shares
#print axioms Ruler170.Shares.probability
#print axioms Ruler170.Shares.jump_right
