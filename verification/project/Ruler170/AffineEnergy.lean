module

public import Ruler170.AffineCharge

/-!
# A dual bound for a prescribed coefficient measure

The cost is computed from the two fixed profiles. The competing
measure enters only the conclusion, through its actual energy.
-/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section
namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

theorem schwarz {F G : Signals} (h : Valid F) (e : Valid G) :
    pairing F G ^ 2 ≤ Shares.power F * Shares.power G := by
  apply Forms.scalar_sq (power_pos _)
  intro t
  have E := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    sub_nonneg.mpr (show 2*t * dot (F i) (G i) ≤
      Spectral.weight (F i)*t^2 + Spectral.weight (G i) from by
      have u := (e i).sub (scaled t (h i))
      have P := dot_nonneg (G i - t • F i)
      rw [dot_sub u (e i) (scaled t (h i)),dot_mul,symm _ (G i),symm _ (F i),
        dot_sub (e i) (e i) (scaled t (h i)),dot_sub (h i) (e i) (scaled t (h i)),
        dot_mul,dot_mul,square,square,symm (G i)] at P
      linarith only [P])
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at E
  unfold Shares.pairing Shares.power
  linarith only [E]

variable {k : Tilt} (p : Profiles k)

def contours (b : ℝ) (f g : Test) : Signals :=
  let I := Icc (b-p.width) (1+p.width)
  (fun i t ↦ I.indicator (fun z ↦ (√(Borel.weight b z))⁻¹) t * (p.N i).apply f.val t) +
  (fun i t ↦ I.indicator (fun z ↦ √(Borel.weight b z)) t * (p.N i).apply g.val t)

def TestCost (p : Profiles k) (b : ℝ) (m : X) (c : ℝ) :=
  ∃ F : Pairing, m = F.charge b k ∧ Shares.power (contours p b F.left F.right) ≤ c^2

theorem paid (s : Setting) (d : Localization.Data s.a s.b s.μ) (w : Corners s)
    {m : X} {c : ℝ} (a : 0 ≤ c) (u : TestCost p s.b m c) :
    |read (residual s) m| ≤ c * √(s.energy k) := by
  obtain ⟨F,rfl,q⟩ := u
  change Shares.power (p.contour s F.left F.right) ≤ c^2 at q
  have E := schwarz (s.valid p.T) (p.valid s F.left F.right)
  rw [s.power_eq d w p.match_H] at E
  rw [F.read_eq s p]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (s.norm_nonneg k),mul_comm (c^2)]
  exact E.trans (mul_le_mul_of_nonneg_left q (s.norm_nonneg k))

end Ruler170.Affine
#print axioms Ruler170.Affine.paid
