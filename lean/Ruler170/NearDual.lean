module

public import Ruler170.RawResult

/-! La lectura de dos desplazamientos opuestos para un factor firmado y un eje fijo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


def image (b w : ℝ) (f g : Test) (q : ℝ → ℝ) (s : ℝ) :=
  screen b w (shift s f) (shift s g) - q

variable {b w : ℝ} {f g : Test} {q h : ℝ → ℝ}

theorem image_ok (b w : ℝ) (f g : Test) (a : Signal q) (s : ℝ) :
    Signal (image b w f g q s) := (screen_ok _ _ _ _).sub a

def readPair (b w : ℝ) (f g : Test) (q h : ℝ → ℝ) (s : ℝ) :=
  dot h (image b w f g q s) + dot h (image b w f g q (-s))

theorem pair_int (a : Signal h) (d : Signal q) (b w : ℝ) (f g : Test)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (e : μ.map Neg.neg = μ) :
    (∫ s, readPair b w f g q h s ∂μ) =
      2 * (dot h (screen b w (mean μ f) (mean μ g)) - μ.real univ * dot h q) := by
  obtain ⟨r,t,E⟩ := Smooth.dual a b w
  let c (s : ℝ) := (Borel.slice r f).val s + (Borel.slice t g).val s - dot h q
  have H : Good c :=
    ((Borel.good _).add (Borel.good _)).sub (Good.const _)
  have L (s : ℝ) : dot h (image b w f g q s) = c s := by
    rw [image,dot_sub a (screen_ok _ _ _ _) d,E,left_read,left_read]
  have F := integral_map (μ := μ) measurable_neg.aemeasurable H.meas.aestronglyMeasurable
  rw [e] at F
  simp only [readPair,L]
  have j : Integrable (fun s ↦ c (-s)) μ := (H.comp measurable_neg).integrable μ
  rw [integral_add (H.integrable μ) j,← F,← two_mul,E]
  dsimp only [c]
  have V := (Borel.good (Borel.slice r f)).integrable μ
  have P := (Borel.good (Borel.slice t g)).integrable μ
  have Z : Integrable (fun s ↦ (Borel.slice r f).val s + (Borel.slice t g).val s) μ := V.add P
  rw [integral_sub Z (integrable_const _),integral_add V P,integral_const,smul_eq_mul,
    Gap.read_mean,Gap.read_mean]

theorem pair_eq {k : Tilt} (p : Profiles k) (v : p.Even) (a : Signal h) (d : Signal q)
    (b : ℝ) (f g : Test) (i : Fin 2) :
    2 * dot h (contours p b f g i - net (p.N i) • q) =
      (∫ s, readPair b p.width f g q h s ∂(p.N i).pos) -
       ∫ s, readPair b p.width f g q h s ∂(p.N i).neg := by
  have Z : contours p b f g i =
      screen b p.width (mean (p.N i).pos f) (mean (p.N i).pos g) -
      screen b p.width (mean (p.N i).neg f) (mean (p.N i).neg g) := by
    funext x
    simp only [contours,screen,lo,hi,Pi.add_apply,Pi.sub_apply,Factor.apply,Switch.spread_eq]
    ring
  rw [pair_int a d b _ f g _ (v i).1,pair_int a d b _ f g _ (v i).2,
    dot_sub a (contour_valid p _ _ _ i) (scaled _ d),dot_mul,Z,
    dot_sub a (screen_ok _ _ _ _) (screen_ok _ _ _ _),net]
  ring

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.pair_int
#check @NearPrice.pair_eq
#print axioms NearPrice.pair_int
#print axioms NearPrice.pair_eq
