module

public import Ruler170.ExtraTrial

/-! Segunda diferencia en términos de incrementos de los dos factores de la correlación. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes Stationary Stationary.Solution
namespace Shift

def second (f : ℝ → ℝ) (x z : ℝ) := f (x+z) + f (x-z) - 2*f x

theorem second_abs (f : ℝ → ℝ) (x z : ℝ) : second f x |z| = second f x z := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,second,second,sub_neg_eq_add,← sub_eq_add_neg,add_comm (f (x-z))]

variable {r b : ℝ} {f h : ℝ → ℝ}

theorem displaced (F : Piece r f) {z : ℝ} (p : 0 ≤ z) :
    Piece (r-z) (fun y ↦ f (y+z)) := by
  refine ⟨F.meas.comp (measurable_id.add_const z),?_,?_⟩
  · obtain ⟨C,c⟩ := F.bdd
    exact ⟨C,fun y ↦ c (y+z)⟩
  intro t ht
  exact F.off _ (fun k ↦ ht ⟨by linarith only [k.1],by linarith only [k.2,p]⟩)

theorem displaced_corr (f h : ℝ → ℝ) (x z : ℝ) :
    Stationary.corr (fun y ↦ f (y+z)) h x = Stationary.corr f h (x-z) := by
  rw [Stationary.corr,Stationary.corr,← integral_add_right_eq_self (fun y ↦ f y*h (y+(x-z))) z]
  simp_rw [show ∀ y : ℝ, y+z+(x-z) = y+x by intro; ring]

theorem identity (F : Piece r f) (H : Piece b h) (x : ℝ) {z : ℝ} (p : 0 ≤ z) :
    second (Stationary.corr f h) x z =
      ∫ y, (f y-f (y+z)) * (h (y+(x+z))-h (y+x)) := by
  have P := displaced F p
  have j := F.product H.integrable (x+z)
  have l := F.product H.integrable x
  have m := P.product H.integrable (x+z)
  have n := P.product H.integrable x
  have i : Integrable (fun y ↦ f y*h (y+(x+z))-f y*h (y+x)) := j.sub l
  have k : Integrable (fun y ↦ f (y+z)*h (y+(x+z))-f (y+z)*h (y+x)) := m.sub n
  simp only [sub_mul]
  simp only [mul_sub]
  rw [integral_sub i k,integral_sub j l,integral_sub m n]
  change _ = (Stationary.corr f h (x+z)-Stationary.corr f h x) -
    (Stationary.corr (fun y ↦ f (y+z)) h (x+z) - Stationary.corr (fun y ↦ f (y+z)) h x)
  rw [displaced_corr,displaced_corr,add_sub_cancel_right,second]
  ring

variable {a : ℝ} {w : ℝ → ℝ} (S : Stationary.Solution a b h w)
include S

theorem seed_piece : Piece (-1) S.seed.val :=
  ⟨(Borel.good S.seed).meas,(Borel.good S.seed).bdd,fun t ht ↦ by
    rw [S.seed_eval]
    exact S.2.1.off _ (fun m ↦ ht (abs_le.mp m.2))⟩

theorem seed_corr (x : ℝ) : Stationary.corr S.seed.val h x = Stationary.symm w h x := by
  rw [Stationary.corr,← S.seed_integral x,
    ← integral_add_right_eq_self (fun y ↦ h y * S.seed.val (x-y)) x]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [S.seed_eval,S.seed_eval,show x-(y+x) = -y by ring,abs_neg,mul_comm]

theorem w_step {x y : ℝ} (l : b ≤ x) (e : x ≤ y) (r : y ≤ 1) :
    |w y-w x| ≤ 7.1*(y-x) := by
  have K : ∀ t, |S.seed.val t| ≤ 1.35 := by
    intro t
    rw [S.seed_eval,abs_of_nonneg (S.w_box _).1]
    exact (S.w_box _).2
  have d := S.corr_step (seed_piece S) K e
  have H : a*w x + Stationary.symm w h x = 1 := S.2.1.eqn _ ⟨l,e.trans r⟩
  have G : a*w y + Stationary.symm w h y = 1 := S.2.1.eqn _ ⟨l.trans e,r⟩
  have q : Stationary.symm w h y - Stationary.symm w h x = -(a*(w y-w x)) := by
    linarith only [H,G]
  rw [seed_corr,seed_corr,q,abs_neg,abs_mul,abs_of_pos S.1.atom_pos] at d
  have p : 0.6096 ≤ a := by linarith only [(abs_le.mp S.1.atom).1]
  linarith only [mul_le_mul_of_nonneg_right p (abs_nonneg (w y-w x)),d,e]

end Shift

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Shift.identity
#check @Shift.seed_piece
#check @Shift.seed_corr
#check @Shift.w_step
#print axioms Shift.identity
#print axioms Shift.seed_piece
#print axioms Shift.seed_corr
#print axioms Shift.w_step
