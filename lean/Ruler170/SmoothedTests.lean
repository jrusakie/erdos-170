module

public import Ruler170.Residual

/-!
# Three smoothed test functions and the resulting multiplier

W, L and Y below stand for KW, g_D and KY in the paper. These tests are
needed only on a fixed compact interval and may use bounded extensions.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel
open Ruler170.Dual

structure Smoothed (s : Setting) where
  W : Test
  L : Test
  Y : Test
  even : ∀ t, W.val (-t) = W.val t
  zero : ∀ t ∈ Icc (-(1/20:ℝ)) (1/20), W.val t = 0
  off : ∀ t, t ≤ 1/20 → L.val t + s.β * Y.val t = 0
  pos : ∀ t ∈ Icc (0:ℝ) (21/20), L.val t + s.β * Y.val t ≤ W.val t

namespace Smoothed
variable {s : Setting} (u : Smoothed s)

def g : Test := u.L + s.β • u.Y
def y : Test := u.W - u.g - rev u.g
def linear := read u.L + s.β • read u.Y
def N := form u.W
def q := read u.W - (read u.W).comp s.K
def r := total - u.N s.F
def r₂ := u.r.comp s.K
def l := u.r₂ - s.a • u.q - u.r

theorem g_apply (t : ℝ) : u.g.val t = u.L.val t + s.β * u.Y.val t := rfl
theorem g_zero (t : ℝ) (ht : t ≤ 1/20) : u.g.val t = 0 := u.off t ht

theorem y_apply (t : ℝ) :
    u.y.val t = u.W.val t - u.g.val t - u.g.val (-t) := rfl

theorem multiplier : Multiplier u.y.val := by
  obtain ⟨C,c⟩ := (good u.y).bdd
  refine ⟨(good u.y).meas,fun t ↦ ?_,fun t ht ↦ ?_,C,fun t _ ↦ (le_abs_self _).trans (c t)⟩
  · rw [y_apply,y_apply,u.even,neg_neg]
    ring
  rw [y_apply,u.g_zero (-t) (by linarith only [ht.1]),sub_zero]
  exact sub_nonneg.mpr (u.pos t ht)

theorem read_g : u.linear = read u.g := by
  apply LinearMap.ext
  intro x
  change x.val u.L + s.β • x.val u.Y = x.val (u.L + s.β • u.Y)
  rw [x.val.map_add,x.val.map_smul]

theorem read_y (x : X) :
    read u.y x = read u.W x - read u.g x - read u.g (flip x) := by
  rw [reverse_read]
  change x.val (u.W-u.g-rev u.g) = x.val u.W - x.val u.g - x.val (rev u.g)
  rw [_root_.map_sub x.val (u.W-u.g) (rev u.g),_root_.map_sub x.val u.W u.g]

theorem q_even (x : X) : u.q (flip x) = u.q x := by
  change read u.W (flip x) - read u.W (smooth s.μ (flip x)) = _
  rw [← commute,reverse_read,reverse_read,rev_eq u.even]
  rfl

theorem at_zero : u.N origin origin = 0 := by
  rw [N,form_origin,at_origin]
  exact u.zero 0 ⟨by norm_num,by norm_num⟩

theorem q_zero : u.q origin = 0 := by
  change read u.W origin - read u.W (smooth s.μ origin) = 0
  rw [at_origin,u.zero 0 ⟨by norm_num,by norm_num⟩,smooth_origin,evaluate]
  have z : u.W.val =ᵐ[kernel s.μ] 0 := by
    filter_upwards [kernel_support s.μ] with t ht
    exact u.zero t ⟨ht.1.le,ht.2.le⟩
  rw [integral_eq_zero_of_ae z,sub_zero]

theorem balance (x : X) :
    u.r x = u.r₂ x - s.a * u.q x - u.l x := by
  rw [l,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem negative_h : u.linear (s.K (flip s.H)) = 0 := by
  have i := Borel.finite s.sol.1.integrable
  have a : ∀ᵐ t ∂plus s.h, 0 ≤ t :=
    (plus_ae s.sol.1.measurable s.sol.1.off).mono fun _ ht ↦ s.b_pos.le.trans ht.1
  rw [s.H_lift,u.read_g]
  exact smooth_zero _ _ a _ u.g_zero

theorem negative_T : u.linear (s.K (flip s.T)) = 0 := by
  rw [read_g]
  exact smooth_zero s.μ (Split.tailLaw s.μ) ((Split.support_tail s.μ).mono
    fun _ ht ↦ ht.1.le) _ u.g_zero

theorem negative_E : u.linear (s.K (flip s.E)) = 0 := by
  rw [Setting.E,flip.map_smul,s.K.map_smul,u.linear.map_smul,u.read_g]
  have h := smooth_zero s.μ (overflow s.μ s.b)
    (s.support_E.mono fun _ h ↦ s.b_pos.le.trans h) u.g u.g_zero
  rw [Setting.K,h,smul_zero]

theorem clipped_gap : u.linear (corr s.U s.G) = 0 := by
  have h := Borel.disjoint _ _ s.support_U s.support_G u.g u.g_zero
  rw [read_g,Setting.U,Setting.G,corr.map_smul,LinearMap.smul_apply,
    (corr _).map_smul,(read u.g).map_smul,(read u.g).map_smul,h,smul_zero,smul_zero]

theorem excess_gap : u.linear (corr s.E s.G) = 0 := by
  have h := Borel.disjoint _ _ s.support_E s.support_G u.g u.g_zero
  rw [read_g,Setting.E,Setting.G,corr.map_smul,LinearMap.smul_apply,
    (corr _).map_smul,(read u.g).map_smul,(read u.g).map_smul,h,smul_zero,smul_zero]

end Smoothed
end Ruler170.Borel
#print axioms Ruler170.Borel.Smoothed.multiplier
#print axioms Ruler170.Borel.Smoothed.negative_h
