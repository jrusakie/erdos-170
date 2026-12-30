module

public import Ruler170.FocusModes

/-! Objetivos de una fila. Los coeficientes del objetivo y de los
sumandos se guardan en la misma escala entera. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Ruler170.Windows

inductive Claim where
  | beam (k : ℕ) (v : Vec)
  | shade (k : ℕ) (y : ℤ)
  | win (w : Win)
  | stairs (i j : ℕ) (a b : ℤ)
  | spread (p : ℤ)
  | zero

namespace Claim

def left : Claim → Tile
  | beam k v => (col k).front v.x v.y
  | _ => .zero

def right : Claim → Tile
  | shade k y => (col k).back y
  | _ => .zero

def gates : Claim → Pair
  | win w => w.code R
  | stairs i j a b => .one ((Steps.prefixCode i a).join (Steps.prefixCode j b))
  | _ => .zero

def valid : Claim → Bool
  | win w => w.valid
  | _ => true

def mainCheck (t : Tile) (n : ℕ) (w : Steps) (l : ℤ) : Claim → Bool
  | spread p => assessMoment t p n w l
  | _ => t.paid n (w.charged l)

noncomputable section

def linear (μ : Measure ℝ) : Claim → ℝ
  | beam k v => v.lin ((col k).view μ)
  | shade k y => (y:ℝ)*(col k).shade μ
  | _ => 0

def cuts (μ : Measure ℝ) : Claim → ℝ
  | win w => Win.value μ w * (R:ℝ)
  | stairs i j a b => μ.real (prefixSet true i)*a + μ.real (prefixSet true j)*b
  | _ => 0

def adjust (μ : Measure ℝ) : Claim → ℝ
  | spread p => -(C:ℝ)*second μ (centre p)
  | _ => 0

def value (μ : Measure ℝ) (o : Claim) : ℝ := o.linear μ + o.cuts μ + o.adjust μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem bundle (hf : Feasible μ) (o : Claim) : Bundle μ o.left o.right (o.linear μ) := by
  cases o with
  | beam k v => exact ⟨_,_,Col.main_fund hf _ (col_ok k) v,Fund.empty _,by simp [linear]⟩
  | shade k y => exact ⟨_,_,Fund.empty _,Col.side_fund μ _ (col_ok k) y,by simp [linear]⟩
  | _ => exact Bundle.zero

theorem duo (μ : Measure ℝ) [IsFiniteMeasure μ] {o : Claim} (g : o.valid = true) :
    Duo μ o.gates (o.cuts μ) := by
  cases o with
  | win w => exact Win.read μ (a := w) g R
  | stairs i j a b =>
    exact Duo.one ((Cash.prefixPay true μ i a).join (Cash.prefixPay true μ j b))
  | _ => exact Duo.zero

theorem main_bound (hf : Feasible μ) {t : Tile} {r s : ℝ}
    {w : Steps} {l : ℤ} {n : ℕ} {o : Claim}
    (h : Fund μ t r) (d : Cash true μ w s) (g : o.mainCheck t n w l = true) :
    μ.real univ*l ≤ (r + o.adjust μ)+s := by
  cases o with
  | spread p => exact moment_lower hf h d (n := n) (p := p) g
  | _ =>
    simp only [adjust,add_zero]
    exact Fund.lower (mem_ae_iff.mpr hf.1) h d (n := n) g

end
end Claim
end Ruler170.Focus
open Ruler170.Focus
#print axioms Claim.duo
#print axioms Claim.bundle
#print axioms Claim.main_bound
