module

public import Ruler170.Pointwise

/-!
# Solving the bordered linear equation

Only the unbordered inverse and a trial direction are used. The direction
may be discontinuous, and only its residual is tested. All estimates are in
the pointwise supremum norm, including at the boundary.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

def linear (a : ℝ) (g v : ℝ → ℝ) (t : ℝ) := a*v t + corr g v t + corr v g t

def joint (a : ℝ) (g : ℝ → ℝ) (x : ℝ) (v : ℝ → ℝ) (t : ℝ) :=
  linear a g v t + x*g t

/-- Only the linear operator acts on the unknown in this hypothesis. -/
structure Inverse (a s : ℝ) (g : ℝ → ℝ) (R : ℝ) : Prop where
  onto : ∀ F : ℝ → ℝ, Measurable F → (∃ B : ℝ, ∀ t ∈ Icc s 1, |F t| ≤ B) →
    ∃ v, Piece s v ∧ ∀ t ∈ Icc s 1, linear a g v t = F t
  norm : ∀ v, Piece s v → ∀ E : ℝ, 0 ≤ E →
    (∀ t ∈ Icc s 1, |linear a g v t| ≤ E) → ∀ t, |v t| ≤ R*E

/-- A trial response to a change in atom size and two weighted residual tests. -/
def Direction (a s : ℝ) (g : ℝ → ℝ) (R lo hi : ℝ) : Prop :=
  ∃ (q : ℝ → ℝ) (E : ℝ), Piece s q ∧ 0 ≤ E ∧
    (∀ t ∈ Icc s 1, |linear a g q t + g t| ≤ E) ∧
    lo + R*E ≤ q s ∧ (∀ t, |q t| + R*E ≤ hi)

/-- Constants for the operator and its response. -/
structure Bound (a s : ℝ) (g : ℝ → ℝ) (R lo hi : ℝ) : Prop where
  base : Piece s g
  inv : Inverse a s g R
  dir : Direction a s g R lo hi
  pos : 0 < lo

variable {a s R lo hi : ℝ} {g f v : ℝ → ℝ}

theorem linear_sub (hg : Piece s g) (hf : Piece s f) (hv : Piece s v) (t : ℝ) :
    linear a g (f-v) t = linear a g f t - linear a g v t := by
  unfold linear
  rw [hg.corr_sub_right hf hv, hf.corr_sub_left hv hg, Pi.sub_apply]
  ring

theorem linear_smul (x : ℝ) (t : ℝ) :
    linear a g (x • v) t = x * linear a g v t := by
  unfold linear corr
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (g _) x, mul_assoc x]
  rw [integral_const_mul, integral_const_mul]
  ring

theorem joint_sub (hg : Piece s g) (hf : Piece s f) (hv : Piece s v) (x y t : ℝ) :
    joint a g (x-y) (f-v) t = joint a g x f t - joint a g y v t := by
  unfold joint
  rw [linear_sub hg hf hv]
  ring

namespace Bound

theorem direction (b : Bound a s g R lo hi) :
    ∃ p, Piece s p ∧ (∀ t ∈ Icc s 1, linear a g p t = -g t) ∧
      lo ≤ p s ∧ (∀ t, |p t| ≤ hi) := by
  obtain ⟨K,hK⟩ := b.base.bdd
  obtain ⟨p,hp,eq⟩ := b.inv.onto (fun t ↦ -g t) b.base.meas.neg
    ⟨K,fun t _ ↦ by rw [abs_neg]; exact hK t⟩
  obtain ⟨q,E,hq,hE,hres,hlo,hhi⟩ := b.dir
  have hh : ∀ t, |(q-p) t| ≤ R*E := by
    refine b.inv.norm _ (hq.sub hp) E hE fun t ht ↦ ?_
    rw [linear_sub b.base hq hp, eq t ht, sub_neg_eq_add]
    exact hres _ ht
  simp only [Pi.sub_apply] at hh
  refine ⟨p,hp,eq,?_,fun t ↦ ?_⟩
  · linarith only [hlo,(abs_le.mp (hh s)).2]
  · have u := abs_sub_le (p t) (q t) 0
    rw [sub_zero,sub_zero,abs_sub_comm (p t)] at u
    linarith only [u,hh t,hhi t]

/-- Supply the missing boundary condition by using the exact direction once. -/
theorem onto (b : Bound a s g R lo hi) (F : ℝ → ℝ) (hF : Measurable F)
    (hB : ∃ B : ℝ, ∀ t ∈ Icc s 1, |F t| ≤ B) (d : ℝ) :
    ∃ x v, Piece s v ∧ v s = d ∧ ∀ t ∈ Icc s 1, joint a g x v t = F t := by
  obtain ⟨p,hp,ep,lp,_⟩ := b.direction
  obtain ⟨u,hu,eu⟩ := b.inv.onto F hF hB
  have pp := b.pos.trans_le lp
  let x := (u s - d)/p s
  refine ⟨-x,u-x • p,hu.sub (hp.smul x),?_,?_⟩
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,x,div_mul_cancel₀ _ pp.ne']
    ring
  · intro t ht
    unfold joint
    rw [linear_sub b.base hu (hp.smul x),linear_smul,eu t ht,ep t ht]
    ring

/-- The two estimates keep the contribution of the boundary residual separate.
In particular that residual does not get charged twice in the mass estimate. -/
theorem control (b : Bound a s g R lo hi) {x E : ℝ} (hv : Piece s v) (hE : 0 ≤ E)
    (hr : ∀ t ∈ Icc s 1, |joint a g x v t| ≤ E) :
    lo * |x| ≤ |v s| + R*E ∧ ∀ t, |v t| ≤ R*E + hi * |x| := by
  obtain ⟨p,hp,ep,lp,up⟩ := b.direction
  have H : ∀ t, |(v-x • p) t| ≤ R*E := by
    refine b.inv.norm _ (hv.sub (hp.smul x)) E hE fun t ht ↦ ?_
    rw [linear_sub b.base hv (hp.smul x),linear_smul,ep t ht,mul_neg,sub_neg_eq_add]
    exact hr t ht
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at H
  constructor
  · have T := abs_sub_le (x*p s) (v s) 0
    rw [sub_zero,sub_zero,abs_sub_comm (x*p s),abs_mul,abs_of_pos (b.pos.trans_le lp)] at T
    linarith only [T,H s,mul_le_mul_of_nonneg_right lp (abs_nonneg x)]
  · intro t
    have T := abs_sub_le (v t) (x*p t) 0
    rw [sub_zero,sub_zero,abs_mul] at T
    linarith only [T,H t,mul_le_mul_of_nonneg_left (up t) (abs_nonneg x)]

end Bound
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Bound.onto
#print axioms Ruler170.Stationary.Bound.control
