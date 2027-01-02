module

public import Ruler170.QuinticSigns
public import Ruler170.Correlation

/-!
# Sharp integration on the four open strips, including the jumps

Endpoint values of the density are declared separately. The primitive
identities are only used inside each strip of the integration variable.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section

namespace Ruler170.Quintic

def g (x : ℝ) := if x < l then 0 else if x ≤ r then p x else if x ≤ 1 then w else 0

theorem on_window {x : ℝ} (hi : x ≤ 1) : g x = Stationary.model x := by
  simp only [g,Stationary.model,hi,ite_true,l,r,w,poly]
  split_ifs <;> first | rfl | linarith

theorem before {x : ℝ} (h : x < l) : g x = 0 := ite_eq_left h

theorem after {x : ℝ} (h : 1 < x) : g x = 0 := by
  have H : r < x := lt_trans (by norm_num [r]) h
  have L : l < x := lt_trans (by norm_num [l]) h
  simp [g,not_lt.mpr L.le,not_le.mpr H,not_le.mpr h]

theorem within {x : ℝ} (lo : l ≤ x) (hi : x ≤ r) : g x = p x := by
  simp [g,not_lt.mpr lo,hi]

theorem flat {x : ℝ} (lo : r < x) (hi : x ≤ 1) : g x = w := by
  have L : l < x := lt_trans (by norm_num [l,r]) lo
  simp [g,not_lt.mpr L.le,not_le.mpr lo,hi]

theorem range_g (x : ℝ) : 0 ≤ g x ∧ g x ≤ 2 := by
  rcases lt_or_ge x l with h|h
  · rw [before h]; norm_num
  rcases le_or_gt x r with hr|hr
  · rw [within h hr]
    exact ⟨positive _ h hr,small _ h hr⟩
  rcases le_or_gt x 1 with h1|h1
  · rw [flat hr h1]; norm_num [w]
  rw [after h1]; norm_num

theorem piece : Stationary.Piece 0 g := by
  refine ⟨?_,⟨2,fun x ↦ ?_⟩,fun x hx ↦ ?_⟩
  · unfold g
    refine Measurable.ite (measurableSet_Iio) measurable_const ?_
    refine Measurable.ite (measurableSet_Iic) ?_ ?_
    · unfold p
      fun_prop
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  · rw [abs_of_nonneg (range_g x).1]; exact (range_g x).2
  rcases not_and_or.mp hx with k|k
  · exact before (lt_trans (not_le.mp k) (by norm_num [l]))
  exact after (not_le.mp k)

private theorem restrict_eq {f : ℝ → ℝ} {u v : ℝ} (hu : u ≤ v)
    (h : ∀ x, x ∉ Icc u v → f x = 0) : (∫ x, f x) = ∫ x in u..v, f x := by
  rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

private theorem join {f : ℝ → ℝ} (h : Integrable f) (u v w : ℝ) :
    (∫ x in u..w, f x) = (∫ x in u..v, f x) + ∫ x in v..w, f x :=
  (intervalIntegral.integral_add_adjacent_intervals h.intervalIntegrable h.intervalIntegrable).symm

private theorem take {u v : ℝ} {f F : ℝ → ℝ} (h : u ≤ v)
    (hf : Integrable f) (c : Continuous F)
    (e : ∀ x ∈ Ioo u v, HasDerivAt F (f x) x) :
    (∫ x in u..v, f x) = F v - F u :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h c.continuousOn e hf.intervalIntegrable

private theorem contV : Continuous (V 0) :=
  continuous_iff_continuousAt.mpr fun x ↦ (primitive x).continuousAt

theorem mass : a + (∫ x, g x) = 243921007760329788419/156250000000000000000 := by
  have e : (∫ x, g x) = ∫ x in l..1, g x := by
    refine restrict_eq (by norm_num [l]) ?_
    intro x h
    rcases not_and_or.mp h with k|k
    · exact before (not_le.mp k)
    exact after (not_le.mp k)
  have f : (∫ x in l..r, g x) = V 0 r - V 0 l := by
    refine take (by norm_num [l,r]) piece.integrable contV ?_
    intro x hx
    rw [within hx.1.le hx.2.le]
    exact primitive x
  have h : (∫ x in r..1, g x) = 1*w - r*w := by
    refine take (F := fun x ↦ x*w) (by norm_num [r]) piece.integrable (by fun_prop) ?_
    intro x hx
    rw [flat hx.1 hx.2.le]
    simpa using (hasDerivAt_id' x).mul_const w
  rw [e,join piece.integrable l r 1,f,h]
  norm_num [a,l,r,w,V,mono]

def product (t x : ℝ) := g x * g (x+t)

theorem product_int (t : ℝ) : Integrable (product t) := piece.product piece.integrable t

theorem interval {t : ℝ} (ht : t ≤ r) :
    phi g t = ∫ x in l..(1-t), product t x := by
  refine restrict_eq (f := product t) (by norm_num [l,r] at *; linarith) ?_
  intro x hx
  rcases not_and_or.mp hx with h|h
  · rw [product,before (not_le.mp h),zero_mul]
  rw [product,after (show 1 < x+t by linarith only [not_le.mp h]),mul_zero]

theorem start {t : ℝ} (ht : 0 ≤ t) (hd : t ≤ r-l) :
    (∫ x in l..(r-t), product t x) = H t (r-t) - H t l := by
  have h : Continuous (H t) :=
    continuous_iff_continuousAt.mpr fun x ↦ (primitiveProd t x).continuousAt
  refine take (by linarith only [hd]) (product_int t) h ?_
  rintro x ⟨u,v⟩
  rw [product,within u.le (show x ≤ r by linarith only [v,ht]),
    within (show l ≤ x+t by linarith only [u,ht]) (show x+t ≤ r by linarith only [v])]
  exact primitiveProd t x

theorem edge {t u v : ℝ} (hl : l ≤ u) (hr : v ≤ r)
    (hs : r ≤ u+t) (he : v+t ≤ 1) (hu : u ≤ v) :
    (∫ x in u..v, product t x) = (V 0 v - V 0 u)*w := by
  rw [sub_mul]
  refine take (F := fun x ↦ V 0 x*w) hu (product_int t) (contV.mul continuous_const) ?_
  rintro x ⟨s,e⟩
  rw [product,within (hl.trans s.le) (e.le.trans hr),
    flat (show r < x+t by linarith only [s,hs]) (show x+t ≤ 1 by linarith only [e,he])]
  exact (primitive x).mul_const w

theorem tail {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ l) :
    (∫ x in r..(1-t), product t x) = (1-t-r)*w^2 := by
  rw [sub_mul]
  refine take (F := fun x ↦ x*w^2) (by norm_num [l,r] at *; linarith)
    (product_int t) (by fun_prop) ?_
  rintro x ⟨s,e⟩
  rw [product,flat s (show x ≤ 1 by linarith only [ht,e]),
    flat (show r < x+t by linarith only [s,ht]) (show x+t ≤ 1 by linarith only [e]),← sq]
  simpa using (hasDerivAt_id' x).mul_const (w^2)

theorem coverage {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    level ≤ a*g t + phi g t := by
  obtain ⟨lo,hi⟩ := ht
  have lr : l+r = 1 := by norm_num [l,r]
  have lr' : l ≤ r-l := by norm_num [l,r]
  have pl : 0 ≤ l := by norm_num [l]
  have sr : r ≤ 1 := by norm_num [r]
  rcases lt_or_ge t l with h|h
  · rw [before h,mul_zero,zero_add,interval (show t ≤ r by linarith only [h,lr',pl]),
      join (product_int t) l (r-t) (1-t),join (product_int t) (r-t) r (1-t),
      start lo (h.le.trans lr'),edge (by linarith only [h,lr']) le_rfl (by linarith)
      (by linarith only [h,lr]) (by linarith only [lo]),tail lo h.le,← add_assoc]
    exact left_bound _ lo h.le
  rcases le_or_gt t (r-l) with v|v
  · rw [within h (by linarith only [pl,v]),interval (by linarith only [pl,v]),
      join (product_int t) l (r-t) (1-t),start lo v,edge (by linarith only [v])
        (by linarith only [h,lr]) (by linarith) (by linarith) (by linarith only [sr])]
    exact middle_bound _ h v
  rcases le_or_gt t r with z|z
  · rw [within h z,interval z,edge le_rfl (by linarith only [h,lr])
      (by linarith only [v]) (by linarith) (by linarith only [lr,z])]
    exact right_bound _ v.le z
  rw [flat z hi]
  exact last_bound.trans (le_add_of_nonneg_right
    (integral_nonneg fun x ↦ mul_nonneg (range_g x).1 (range_g _).1))

end Ruler170.Quintic
#print axioms Ruler170.Quintic.coverage
#print axioms Ruler170.Quintic.mass
