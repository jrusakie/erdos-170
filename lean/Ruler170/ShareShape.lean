module

public import Ruler170.SharePairing
public import Ruler170.ShareDual

/-!
# Endpoint signs for the two jumps

The response at the right endpoint is recovered directly from its
linear equation. It need not be supplied by an interval calculation.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

open Ruler170.Dual

variable (s : Setting)

def shape : Test :=
  ⟨s.h + s.β • s.p,Good.add ⟨s.sol.1.piece.meas,s.sol.1.piece.bdd⟩
      (Good.smul ⟨s.slope.piece.meas,s.slope.piece.bdd⟩ s.β)⟩

theorem shape_piece : Stationary.Piece s.b (shape s).val :=
  s.sol.1.piece.add (s.slope.piece.smul s.β)

theorem shape_signed : signed (shape s).val (shape_piece s).integrable = s.H + s.β • s.P :=
  (signed_add s.sol.1.integrable (s.slope.piece.integrable.const_mul s.β)).trans
    (congrArg (s.H + ·) (signed_smul s.slope.piece.integrable s.β))

theorem terminal {f g : ℝ → ℝ} (a : Stationary.Piece s.b f) (b : Stationary.Piece s.b g) :
    Stationary.corr f g 1 = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with t
  change f t*g (t+1) = (0:ℝ)
  by_cases e : t ∈ Icc s.b 1
  · rw [b.off (t+1) (fun h ↦ by linarith only [s.b_pos,e.1,h.2]),mul_zero]
  rw [a.off t e,zero_mul]

theorem response : s.a * s.p 1 = -s.h 1 := by
  have E := s.slope.eqn 1 ⟨s.b_le,le_rfl⟩
  rw [Stationary.linear,terminal s s.sol.1.piece s.slope.piece,
    terminal s s.slope.piece s.sol.1.piece,add_zero,add_zero] at E
  exact E

theorem end_pos (d : Localization.Data s.a s.b s.μ) (l : 0.62660077360 ≤ s.a) :
    0 ≤ (shape s).val 1 := by
  have a : 0 < s.a := s.sol.1.profile.atom
  have b : 0 ≤ s.a - s.β := by linarith only [s.high_beta d,l]
  have C : s.a * (shape s).val 1 = (s.a - s.β) * s.h 1 := by
    change s.a * (s.h 1 + s.β * s.p 1) = _
    rw [mul_add,mul_left_comm s.a,response s]
    ring
  exact nonneg_of_mul_nonneg_right (C.symm ▸ mul_nonneg b (s.sol.1.nonneg 1)) a

variable {s : Setting} (w : Corners s) (k : Tilt)

def adjusted := w.W - s.β • w.Y

theorem start_pos (d : Localization.Data s.a s.b s.μ) : 0 ≤ (adjusted w).val s.b :=
  (w.endpoints (s.low_beta d) (s.high_beta d)).1 s.b
    ⟨le_rfl,by linarith only [s.b_le]⟩

theorem linear_int (s : Setting) :
    Integrable (mean k.H s.sourceTest).val := by
  have a : Signal s.source := ⟨s.source_good,s.source_piece.integrable⟩
  have e : (mean k.H s.sourceTest).val = spread k.H s.source := funext (mean_apply _ _)
  rw [e]
  exact (a.smeared k.H).first

end Ruler170.Shares
#print axioms Ruler170.Shares.end_pos
