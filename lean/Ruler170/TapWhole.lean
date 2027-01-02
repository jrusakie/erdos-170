module

public import Ruler170.TapGlue

/-! Lectura de los tres nodos incluso fuera del intervalo de la tabla. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


namespace Cubic

def nilState : Tower ℤ := ⟨0,0,0,0⟩

def tower (T : Table) (x : ℝ) :=
  if x < Enclose.edge knot then state T.den nilState else through T.den nilState T.rows x

variable {T : Table}

theorem tower_left (v : chain knot T.rows = true) {x : ℝ} (l : x ≤ Enclose.edge knot) :
    tower T x = state T.den nilState := by
  rcases l.eq_or_lt with rfl|u
  · rw [tower,ite_eq_right (lt_irrefl _),first_edge v]
  rw [tower,ite_eq_left u]

theorem whole (v : chain knot T.rows = true) {a b : ℝ} (h : a ≤ b) :
    Across T.val (tower T) a b := by
  apply cut (ps := T.rows) (d := T.den) h (Enclose.edge knot)
  · intro y ay yt s _ r
    have H : (∫ x in Ioc a y, strip T.val s r x) = 0 := by
      rw [integral_Ioc_eq_integral_Ioo]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      rw [strip,Table.val,pieces_off _ v (fun m ↦ hx.2.not_ge (yt.trans m.1)),zero_mul]
    change (∫ x in Ioc a y, strip T.val s r x) = _
    rw [H,trace,trace,tower_left v yt,tower_left v (ay.trans yt)]
    simp [block,state,nilState]
  · intro x tx xb
    apply (across_tail v T.den nilState tx xb).congr
    · rw [tower,ite_eq_right tx.not_gt]
    · rw [tower,ite_eq_right (tx.trans xb).not_gt]
    exact fun _ _ ↦ rfl

theorem tap_table (v : chain knot T.rows = true) (p : Borel.Good T.val) (z : ℝ) :
    tap weight T.val z = evaluate (tower T) z :=
  by_delta p (whole v (sub_le_self z dx_pos.le)) (whole v (le_add_of_nonneg_right dx_pos.le))

def fixed (c z x : ℝ) : Tower ℝ :=
  ⟨c*(x-z),c*(x-z)^2/2,c*(x-z)^3/6,c*(x-z)^4/24⟩

theorem fixed_smooth (c z : ℝ) : Smooth (fun _ ↦ c) (fixed c z) := by
  have H (t : ℝ) := (hasDerivAt_id' t).sub_const z
  refine ⟨continuous_const,?_,?_,?_,?_⟩
  · intro t
    simpa only [mul_one] using! (H t).const_mul c
  · intro t
    convert (((H t).pow 2).const_mul c).div_const 2 using 1 <;> simp [fixed]; ring
  · intro t
    convert (((H t).pow 3).const_mul c).div_const 6 using 1 <;> simp [fixed]; ring
  · intro t
    convert (((H t).pow 4).const_mul c).div_const 24 using 1 <;> simp [fixed]; ring

theorem tap_fixed (c z : ℝ) :
    tap weight (fun _ ↦ c) z = c*(dx + dx^3/3) := by
  have H := fixed_smooth c z
  rw [by_delta (Borel.Good.const c) (H.across (sub_le_self z dx_pos.le))
    (H.across (le_add_of_nonneg_right dx_pos.le)),evaluate]
  simp only [delta,fixed,sub_self,add_sub_cancel_left]
  rw [div_eq_iff dx_pos.ne']
  ring

def sample (T : Table) (c z : ℝ) := c*(dx + dx^3/3) + evaluate (tower T) z

theorem tap_sample (v : chain knot T.rows = true) (p : Borel.Good T.val) (c z : ℝ) :
    tap weight (fun x ↦ c + T.val x) z = sample T c z := by
  rw [sample,← tap_fixed c z,← tap_table v p z]
  simp only [tap,add_mul]
  rw [integral_add (on_zone (Borel.Good.const c) cont z) (on_zone p cont z),add_div]

end Cubic

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Cubic.whole
#check @Cubic.tap_fixed
#check @Cubic.tap_sample
#print axioms Cubic.whole
#print axioms Cubic.tap_fixed
#print axioms Cubic.tap_sample
