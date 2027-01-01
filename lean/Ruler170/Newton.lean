module

public import Ruler170.Linearized

/-!
# One contracting map for the entire uniqueness window

All competitors start in a common closed sup ball. The nonlinear residual
is bounded using only the overlap of the supports, including for bounded
measurable functions which have no modulus of continuity.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

/-- Uniform tests at one prescribed boundary. The base function is the
clipped trial polynomial, with the right-hand convention at the knots. -/
structure Trial (a s : ℝ) (g : ℝ → ℝ) : Prop where
  loc : s ∈ axis
  atom : |a - 0.6266| ≤ 0.000001
  poly : ∀ t ∈ Icc (0:ℝ) 1, |g t - model t| ≤ 0.00075
  bound : Bound a s g 7.726 5.24 5.32
  bd : |g s| ≤ 0.000307
  residual : ∀ t ∈ Icc s 1, |a*g t + phi g t - 1| ≤ 0.000192

def quadratic (x : ℝ) (f : ℝ → ℝ) (t : ℝ) := x*f t + phi f t

def rhs (a : ℝ) (g : ℝ → ℝ) (x : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  -(a*g t + phi g t - 1) - quadratic x f t

def Step (a s : ℝ) (g : ℝ → ℝ) (x : ℝ) (f : ℝ → ℝ) (y : ℝ) (v : ℝ → ℝ) : Prop :=
  v s = -g s ∧ ∀ t ∈ Icc s 1, joint a g y v t = rhs a g x f t

variable {a s x u r : ℝ} {g f v : ℝ → ℝ}

theorem quad_bound (hf : Piece s f) (hs : s ∈ axis)
    {A B t : ℝ} (ht : s ≤ t) (hx : |x| ≤ A) (hb : ∀ z, |f z| ≤ B) :
    |quadratic x f t| ≤ A*B + 0.68*B*B := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (hf.corr_le hf hs ht hb hb))
  rw [abs_mul]
  exact mul_le_mul hx (hb _) (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem quad_diff (hf : Box s r x f) (hv : Box s r u v) (hs : s ∈ axis)
    {d t : ℝ} (ht : s ≤ t) (hxu : |x-u| ≤ d) (hfv : ∀ z, |f z - v z| ≤ d) :
    |quadratic x f t - quadratic u v t| ≤ 3.36*r*d := by
  have K : quadratic x f t - quadratic u v t =
      ((x-u)*f t + u*(f t-v t)) + (corr (f-v) f t + corr v (f-v) t) := by
    unfold quadratic
    rw [hf.piece.corr_sub_left hv.piece hf.piece, hv.piece.corr_sub_right hf.piece hv.piece]
    change x*f t + corr f f t - (u*v t + corr v v t) = _
    ring
  have h₁ : |(x-u)*f t| ≤ d*r := by
    rw [abs_mul]
    exact mul_le_mul hxu (hf.func _) (abs_nonneg _) ((abs_nonneg _).trans hxu)
  have h₂ : |u*(f t - v t)| ≤ r*d := by
    rw [abs_mul]
    exact mul_le_mul hv.scalar (hfv _) (abs_nonneg _) ((abs_nonneg _).trans hv.scalar)
  have h₃ := (hf.piece.sub hv.piece).corr_le hf.piece hs ht hfv hf.func
  have h₄ := hv.piece.corr_le (hf.piece.sub hv.piece) hs ht hv.func hfv
  rw [K]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    ((abs_add_le _ _).trans (add_le_add h₃ h₄))).trans_eq (by ring))

theorem step_fixed (hg : Piece s g) (hf : Piece s f) :
    Step a s g x f x f ↔
      (g+f) s = 0 ∧ ∀ t ∈ Icc s 1, (a+x)*(g+f) t + phi (g+f) t = 1 := by
  unfold Step
  refine and_congr ?_ ?_
  · rw [Pi.add_apply,add_comm]
    exact eq_neg_iff_add_eq_zero
  · refine forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
    unfold joint linear rhs quadratic
    rw [hg.expansion hf,Pi.add_apply]
    constructor <;> intro H <;> linarith only [H]

namespace Trial
variable (data : Trial a s g)
include data

theorem output (hf : Box s 0.018 x f) :
    ∃ y v, Box s 0.012 y v ∧ Step a s g x f y v := by
  have hg := data.bound.base
  have meas : Measurable (rhs a g x f) := by
    unfold rhs quadratic
    exact (((measurable_const.mul hg.meas).add hg.continuous_phi.measurable).sub
      measurable_const).neg.sub ((measurable_const.mul hf.piece.meas).add hf.piece.continuous_phi.measurable)
  have H (t : ℝ) (ht : t ∈ Icc s 1) : |rhs a g x f t| ≤ 0.00073632 := by
    unfold rhs
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith only [data.residual t ht,quad_bound hf.piece data.loc ht.1 hf.scalar hf.func]
  obtain ⟨y,v,hv,eq,sol⟩ := data.bound.onto (rhs a g x f) meas ⟨_,H⟩ (-g s)
  obtain ⟨ls,lv⟩ := data.bound.control (x := y) hv (E := 0.00073632) (by norm_num)
    (fun t ht ↦ by rw [sol t ht]; exact H t ht)
  rw [eq,abs_neg] at ls
  refine ⟨y,v,⟨hv,?_,fun t ↦ ?_⟩,eq,sol⟩
  · linarith only [ls,data.bd]
  · linarith only [ls,lv t,data.bd]

theorem contraction {x' y y' : ℝ} {f' w : ℝ → ℝ}
    (hf : Box s 0.018 x f) (hf' : Box s 0.018 x' f')
    (hv : Box s 0.018 y v) (hw : Box s 0.018 y' w)
    (e : Step a s g x f y v) (e' : Step a s g x' f' y' w)
    (d : ℝ) (hd : 0 ≤ d) (hx : |x-x'| ≤ d) (hb : ∀ t, |f t - f' t| ≤ d) :
    |y-y'| ≤ 0.942*d ∧ ∀ t, |v t - w t| ≤ 0.942*d := by
  have HH (t : ℝ) (ht : t ∈ Icc s 1) :
      |joint a g (y-y') (v-w) t| ≤ 3.36*0.018*d := by
    rw [joint_sub data.bound.base hv.piece hw.piece,e.2 _ ht,e'.2 _ ht]
    unfold rhs
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact quad_diff hf hf' data.loc ht.1 hx hb
  obtain ⟨ls,lv⟩ := data.bound.control (hv.piece.sub hw.piece) (by positivity) HH
  rw [Pi.sub_apply,e.1,e'.1,sub_self,abs_zero] at ls
  constructor
  · linarith only [ls,hd]
  · intro t
    have H := lv t
    rw [Pi.sub_apply] at H
    linarith only [H,ls,hd]

theorem fixed :
    ∃ x f, Box s 0.012 x f ∧ Step a s g x f x f ∧
      ∀ y v, Box s 0.018 y v → Step a s g y v y v → y = x ∧ v = f := by
  have out (u v) (hv : Box s 0.018 u v) : ∃ y w, Box s 0.018 y w ∧ Step a s g u v y w := by
    obtain ⟨y,w,b,h⟩ := data.output hv
    exact ⟨y,w,b.mono (by norm_num),h⟩
  obtain ⟨u,v,b,h,uniq⟩ := Box.solve s 0.018 (by norm_num) (Step a s g)
    out 0.942 (by norm_num) (by norm_num)
    (fun _ _ _ _ _ _ _ _ ↦ data.contraction)
  obtain ⟨y,w,hw,e⟩ := data.output b
  obtain ⟨l,r'⟩ := data.contraction b b b (hw.mono (by norm_num)) h e 0
    le_rfl (by simp) (fun _ ↦ by simp)
  have f₁ : u = y := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using l))
  have f₂ : v = w := funext fun t ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using r' t))
  exact ⟨u,v,by rwa [f₁,f₂],h,uniq⟩

theorem of_fixed (hf : Box s 0.012 x f) (h : Step a s g x f x f) :
    Candidate (a+x) s (g+f) := by
  have hp := data.bound.base.add hf.piece
  obtain ⟨bd,eq⟩ := (step_fixed data.bound.base hf.piece).mp h
  have ha := abs_le.mp data.atom
  have hu := abs_le.mp hf.scalar
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,data.loc,?_,hp.off,
    hp.continuous_of_equation (by linarith) eq,bd,eq⟩
  intro t ht
  rw [Pi.add_apply]
  obtain ⟨hl,hr⟩ := abs_le.mp (data.poly t ht)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf.func t)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem to_fixed (hc : Candidate u s v) :
    Box s 0.018 (u-a) (v-g) ∧ Step a s g (u-a) (v-g) (u-a) (v-g) := by
  have hp := hc.piece.sub data.bound.base
  refine ⟨⟨hp,?_,?_⟩,(step_fixed data.bound.base hp).mpr ?_⟩
  · have H := abs_sub_le u 0.6266 a
    rw [abs_sub_comm 0.6266 a] at H
    linarith only [hc.atom,data.atom,H]
  · intro t
    rw [Pi.sub_apply]
    by_cases ht : t ∈ Icc s 1
    · have h₀ : t ∈ Icc (0:ℝ) 1 := ⟨hc.start_pos.le.trans ht.1,ht.2⟩
      have H := abs_sub_le (v t) (model t) (g t)
      rw [abs_sub_comm (model t) (g t)] at H
      linarith only [H,hc.close t h₀,data.poly t h₀]
    · rw [hc.off t ht,data.bound.base.off t ht]
      norm_num
  · rw [add_sub_cancel, add_sub_cancel]
    exact ⟨hc.boundary,hc.eqn⟩

/-- Existence and uniqueness at one boundary, including every competitor in
the printed window and not just the outputs of the contraction. -/
theorem branch : ∃ u v, Candidate u s v ∧
    ∀ x f, Candidate x s f → x = u ∧ f = v := by
  obtain ⟨u,v,hv,e,unique⟩ := data.fixed
  refine ⟨_,_,data.of_fixed hv e,?_⟩
  intro y f h
  obtain ⟨hb,he⟩ := data.to_fixed h
  obtain ⟨hx,hf⟩ := unique _ _ hb he
  rw [← hx,← hf,add_sub_cancel,add_sub_cancel]
  exact ⟨rfl,rfl⟩

end Trial
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Trial.branch
