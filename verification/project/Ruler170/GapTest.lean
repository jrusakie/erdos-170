module

public import Ruler170.Slices

/-!
# An exact single-point expression for the gap block

Both cross terms involving a second gap point are charged at the larger
point. This is possible even for an atom of the gap measure.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel.Smoothed
open Ruler170.Dual Identity Identity.Terms
variable {s : Setting} (u : Smoothed s)

def fixed_G :=
  u.terms.r origin - s.β * u.terms.N s.P origin + u.terms.q u.terms.H -
    u.terms.w₂ s.R + read u.g (s.K u.terms.H) + s.β * read u.Y (s.K s.R)

def gapTest : Test :=
  u.rr - u.terms.α • u.W + s.A • u.rq - s.β • u.rp -
    u.rd + slice u.terms.H u.g + slice s.R u.g +
    s.A • right (lift (kernel s.μ)) u.g +
    right s.G u.g - right s.G (rising u.W) - fixed u.fixed_G

theorem gap_expansion :
    u.G = u.terms.r s.G - u.terms.α * read u.W s.G + s.A * u.terms.q s.G -
      s.β * u.terms.N s.P s.G - u.terms.N s.R s.G +
      read u.g (corr s.G u.terms.H) + read u.g (corr s.G s.R) +
      s.A * read u.g (s.K s.G) + read u.g (corr s.G s.G) -
      u.terms.N s.G s.G / 2 - u.fixed_G * s.γ := by
  let t := u.terms
  have H (F : X →ₗ[ℝ] ℝ) : F t.hat = F s.G - s.γ * F origin := by
    change F (s.G - s.γ • origin) = _
    rw [_root_.map_sub F s.G (s.γ • origin),F.map_smul,smul_eq_mul]
  have C : t.g t.RG =
      read u.g (corr s.G t.H) - s.γ * read u.g (s.K t.H) +
      read u.g (corr s.G s.R) + s.A * read u.g (s.K s.G) + read u.g (corr s.G s.G) := by
    rw [RG,show t.A = s.A from u.atom,show t.g = read u.g from u.g_pair]
    change read u.g (corr s.G t.H - s.γ • s.K t.H + corr s.G s.R +
      s.A • s.K s.G + corr s.G s.G) = _
    rw [(read u.g).map_add,(read u.g).map_add,(read u.g).map_add,
      _root_.map_sub (read u.g) (corr s.G t.H) (s.γ • s.K t.H),
      (read u.g).map_smul,(read u.g).map_smul,smul_eq_mul,smul_eq_mul]
  have W : t.N t.o t.G = read u.W s.G := congrArg (fun F : X →ₗ[ℝ] ℝ ↦ F s.G) u.test
  change t.gapForm = _
  rw [gapForm,GD,Gg,H,H,C,W,show t.A = s.A from u.atom]
  unfold fixed_G
  change t.r s.G - s.γ * t.r origin - t.α * read u.W s.G + s.A * t.q s.G -
    s.β * (t.N s.P s.G - s.γ * t.N s.P origin) - s.γ * t.q t.H +
    (-t.N s.R s.G + s.γ * t.w₂ s.R) +
    (read u.g (corr s.G t.H) - s.γ * read u.g (s.K t.H) +
     read u.g (corr s.G s.R) + s.A * read u.g (s.K s.G) + read u.g (corr s.G s.G) -
     s.γ * s.β * read u.Y (s.K s.R)) - t.N s.G s.G / 2 = _
  dsimp only [t]
  ring

theorem gap_read : read u.gapTest s.G = u.G := by
  rw [gap_expansion,gapTest]
  simp only [read_add,read_sub,read_smul,u.half_G,u.read_rr,u.read_rq,u.read_rp,
    u.read_rd,read_fixed,s.total_G,read_left,read_right]
  rfl

theorem gap_integral :
    (∫ t, u.gapTest.val t ∂(cross s.μ).restrict (Ioo 0 s.b)) = s.A*u.G := by
  rw [← gap_read,Setting.G,(read _).map_smul,smul_eq_mul,← mul_assoc,
    mul_div_cancel₀ _ s.a_pos.ne',one_mul]
  rfl

end Ruler170.Borel.Smoothed
#print axioms Ruler170.Borel.Smoothed.gap_integral
