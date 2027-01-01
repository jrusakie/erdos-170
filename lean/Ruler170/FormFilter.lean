module

public import Ruler170.FormFactor

/-!
# Splitting the original two-variable integrals by profile

The signed density D occurs twice. One copy enters the signal, the
other the test. The filtering identities keep all mixture weights.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def root (b : ℝ) (F : ℝ → ℝ) (x : ℝ) := F x / √(Borel.weight b x)
def raised (b : ℝ) (F : ℝ → ℝ) (x : ℝ) := √(Borel.weight b x) * F x

def differenceForm (b : ℝ) (W F : ℝ → ℝ) := dot (root b F) (dif (root b F) W)
def lineForm (b : ℝ) (h F : ℝ → ℝ) := dot (raised b F) (lin (root b F) h)

variable {k : Tilt} (p : Profiles k) (s : Setting)

theorem signal : Signal s.D := ⟨good (residual s),s.piece.integrable⟩

theorem uncover (i : Fin 2) : root s.b (s.components p.T i) = (p.N i).apply s.D := by
  funext t
  rw [root,p.first,mul_div_cancel_left₀ _ (sqrt_pos_of_pos (weight_pos _ _)).ne']

theorem recover (i : Fin 2) : raised s.b (s.components p.T i) = (p.P i).apply s.source :=
  (funext (p.second s i)).symm

theorem diff_part (W : Test) (i : Fin 2) :
    dot (s.components p.T i) (p.low s (right s.R W) i) =
      differenceForm s.b W.val (s.components p.T i) := by
  have E : (right s.R W).val = dif s.D W.val := funext (read_dif (signal s) W)
  rw [p.first_dot,E,differenceForm,uncover,← factor_dif (signal s) W,
    factor_dot _ _ (signal s) (dif_good (signal s) W)]
  rfl

theorem lin_part (a : p.Even) (h : Test) (i : Fin 2) :
    dot (s.components p.T i) (p.high s (line s.R h) i) =
      lineForm s.b h.val (s.components p.T i) := by
  have E : (line s.R h).val = lin s.D h.val := funext (read_lin (signal s) h)
  have L : Signal s.source := ⟨s.source_good,s.source_piece.integrable⟩
  rw [p.second_dot,E,lineForm,uncover,recover,← factor_lin (signal s) h _ (a i),
    factor_dot _ _ L (lin_good (signal s) h)]

include p in
theorem difference_sum (W : Test) :
    read (mean k.K W) (corr s.R s.R) =
      ∑ i, differenceForm s.b W.val (s.components p.T i) := by
  rw [← read_right,← commute,← p.lower_sum]
  exact Finset.sum_congr rfl fun i _ ↦ diff_part p s W i

theorem line_sum (a : p.Even) (h : Test) (c : Integrable h.val) :
    read (mean k.H s.sourceTest) (corr s.R (signed h.val c)) =
      ∑ i, lineForm s.b h.val (s.components p.T i) := by
  have E : (line s.R h).val = lin s.D h.val := funext (read_lin (signal s) h)
  refine (switch (signal s) h _ (linear_int k s) c).trans ?_
  rw [← E,← p.upper_sum]
  exact Finset.sum_congr rfl fun i _ ↦ lin_part p s a h i

end Ruler170.Forms
#print axioms Ruler170.Forms.difference_sum
#print axioms Ruler170.Forms.line_sum
