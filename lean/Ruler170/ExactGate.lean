module

public import Ruler170.ExactPrimitive

/-!
# Rational jumps and their endpoint conventions

A gate contains its own value at the knot. In products and subsequent
clipping these bits matter even though Lebesgue integration ignores them.
-/

@[expose] public section
open MeasureTheory Set Polynomial

namespace Ruler170.Exact
open PolynomialTrial

namespace Poly

/-- Discard superfluous highest powers after a correlation. -/
def prepend (a : ℚ) (p : Poly) : Poly :=
  match p with
  | .nil => if a = 0 then .nil else .cons a .nil
  | .cons b q => .cons a (.cons b q)

def trim : Poly → Poly
  | .nil => .nil
  | .cons a p => prepend a (trim p)

theorem prepend_val (a : ℚ) (p : Poly) (x : ℝ) :
    val (prepend a p) x = a + x * val p x := by
  cases p with
  | nil =>
    rw [prepend]
    split
    · next eq =>
      rw [eq]
      change (0:ℝ) = ((0:ℚ):ℝ) + x * 0
      simp
    · rfl
  | cons _ _ => rfl

theorem trim_val (p : Poly) (x : ℝ) : val (trim p) x = val p x := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [trim,prepend_val,ih]; rfl

noncomputable def decode : Poly → ℚ[X]
  | .nil => 0
  | .cons a p => C a + X * decode p

theorem decoded (p : Poly) (x : ℝ) : ev x (decode p) = val p x := by
  induction p with
  | nil => rw [decode,map_zero]; rfl
  | cons a p ih => rw [decode,map_add,map_mul,ev_C,ev_X,ih]; rfl

theorem add (p q : Poly) (x : ℝ) : val (p+q) x = val p x + val q x :=
  (atPoint x).add _ _

theorem neg (p : Poly) (x : ℝ) : val (-p) x = -val p x := (atPoint x).neg _

theorem val_scale (p : Poly) (q : ℚ) (x : ℝ) : val (p.scale q) x = q * val p x :=
  Meaning.rational.val_scale x q p

end Poly

def meet (a b : Cut) : Cut :=
  if a.x < b.x then b else if b.x < a.x then a else ⟨a.x,a.closed && b.closed⟩

theorem cut_le {a : Cut} {x : ℝ} (h : a.onR x) : (a.x:ℝ) ≤ x := by
  unfold Cut.onR at h
  split at h
  · exact h
  · exact h.le

theorem meet_on (a b : Cut) (x : ℝ) : (meet a b).onR x ↔ a.onR x ∧ b.onR x := by
  unfold meet
  split
  next h =>
    have l : (a.x:ℝ) < b.x := by exact_mod_cast h
    exact ⟨fun z ↦ ⟨Cut.above (l.trans_le (cut_le z)),z⟩,
      And.right⟩
  next h =>
    split
    next k =>
      have l : (b.x:ℝ) < a.x := by exact_mod_cast k
      exact ⟨fun z ↦ ⟨z,Cut.above (l.trans_le (cut_le z))⟩,
        And.left⟩
    next k =>
      have u := le_antisymm (le_of_not_gt k) (le_of_not_gt h)
      cases pa : a.closed <;> cases pb : b.closed <;>
        simp [Cut.onR,u,pa,pb] <;> exact fun e ↦ e.le

structure Gate where
  cut : Cut
  p : Poly

namespace Gate

def atQ (j : Gate) (x : ℚ) : ℚ := if j.cut.active x then j.p.atQ x else 0
def coeff (j : Gate) (q : ℚ) : Gate := ⟨j.cut,j.p.scale q⟩
def after (j : Gate) (c : Cut) : Gate := ⟨meet j.cut c,j.p⟩
def pair (j k : Gate) : Gate :=
  ⟨⟨k.cut.x-j.cut.x,false⟩,-Poly.trim (Poly.inner j.p k.p j.cut.x k.cut.x)⟩
def area (j : Gate) (a b : ℚ) : ℚ :=
  if j.cut.x < b then j.p.area (max a j.cut.x) b else 0

noncomputable def val (j : Gate) (x : ℝ) := if j.cut.onR x then j.p.val x else 0
noncomputable def low (j : Gate) (x : ℝ) := val j x - j.p.val x
noncomputable def decode (j : Gate) : Jump := ⟨j.cut,j.p.decode⟩

theorem decoded (j : Gate) (x : ℝ) : j.decode.right.run x = j.val x := by
  simp only [decode,Jump.right,Tape.run,Poly.decoded,val]

theorem left (j : Gate) (x : ℝ) : j.decode.left x = j.low x := by
  rw [Jump.left_eq,decoded,low]
  exact congrArg (j.val x - ·) (Poly.decoded j.p x)

theorem atQ_eq (j : Gate) (x : ℚ) : (j.atQ x:ℝ) = j.val x := by
  by_cases h : j.cut.active x = true <;> simp [atQ,val,Cut.rat,h,Poly.eval]

theorem coeff_val (j : Gate) (q : ℚ) (x : ℝ) : (j.coeff q).val x = q * j.val x := by
  by_cases h : j.cut.onR x <;> simp [coeff,val,h,Poly.val_scale]

theorem after_val (j : Gate) (c : Cut) (x : ℝ) :
    (j.after c).val x = if c.onR x then j.val x else 0 := by
  by_cases h : c.onR x <;> simp [after,val,meet_on,h]

theorem integrable (j k : Gate) (t : ℝ) :
    Integrable (fun x ↦ j.low x * k.val (x+t)) := by
  have e : j.decode.prod k.decode t = fun x ↦ j.low x * k.val (x+t) := by
    funext x
    rw [Jump.prod,left,decoded]
  rw [← e]
  exact j.decode.integrable k.decode t

theorem integral (j k : Gate) (t : ℝ) :
    (∫ x, j.low x * k.val (x+t)) = (j.pair k).val t := by
  have E := j.decode.integral k.decode t
  simp only [Jump.prod,left,decoded] at E
  rw [E]
  have F : ev t (strip (mixed j.p.decode k.p.decode) j.cut.x k.cut.x) =
      (Poly.inner j.p k.p j.cut.x k.cut.x).val t := by
    rw [← strip_eval,Poly.inner_eval]
    simp_rw [Poly.decoded]
  simp only [Jump.cross,Tape.run,decode,map_neg,F,val,pair,Poly.neg,Poly.trim_val]

theorem locally (j : Gate) (a b : ℝ) : IntervalIntegrable j.val volume a b := by
  rw [intervalIntegrable_iff']
  have e : j.val = {t | j.cut.onR t}.indicator j.p.val := by
    funext x
    by_cases h : j.cut.onR x <;> simp [indicator,val,h]
  rw [e]
  exact ((Meaning.rational.continuous j.p).integrableOn_Icc).indicator j.cut.meas

theorem area_cast (j : Gate) (a b : ℚ) (h : a ≤ b) :
    (∫ x in (a:ℝ)..(b:ℝ), j.val x) = (j.area a b:ℝ) := by
  have above (c : ℚ) (hc : j.cut.x ≤ c) (hu : c ≤ b) :
      (∫ x in (c:ℝ)..(b:ℝ), j.val x) = (j.p.area c b:ℝ) := by
    rw [← Poly.integral]
    apply intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast hu)
    intro x hx
    have e : j.cut.onR x := Cut.above (lt_of_le_of_lt (by exact_mod_cast hc) hx.1)
    rw [val,ite_eq_left e]
  have below (c : ℚ) (hc : c ≤ j.cut.x) (hl : a ≤ c) :
      (∫ x in (a:ℝ)..(c:ℝ), j.val x) = 0 := by
    refine Eq.trans ?_ (show (∫ _x in (a:ℝ)..(c:ℝ), (0:ℝ)) = 0 from intervalIntegral.integral_zero)
    apply intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast hl)
    intro x hx
    have e : ¬ j.cut.onR x := Cut.below (lt_of_lt_of_le hx.2 (by exact_mod_cast hc))
    rw [val,ite_eq_right e]
  unfold area
  split
  next u =>
    rcases le_total j.cut.x a with l|l
    · rw [max_eq_left l,above a l h]
    rw [max_eq_right l,
      ← intervalIntegral.integral_add_adjacent_intervals (j.locally _ (j.cut.x:ℝ)) (j.locally _ _),
      below _ le_rfl l,above _ le_rfl u.le,zero_add]
  next u => rw [Rat.cast_zero,below b (le_of_not_gt u) h]

end Gate
end Ruler170.Exact
