module

public import Ruler170.Newton

/-!
# Error at the rational trial boundary

The pointwise bound on a solution is improved twice without solving a new
fixed point problem. The mass calculation pays a separate boundary residual.
The symbols in the decimal enclosure are exact rational numbers in ℝ.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

def a₀ : ℝ := 0.6266007736100923862551236322077038007956727214800062929
def b₀ : ℝ := 0.160197160517235491630022977709940886996095991
def printed : ℝ := 1.5610178211032992034381358678503554035819193
def centre : ℝ := 1.56101782110329920343813586785035540358191931
def printedSq : ℝ := 2.43677663780209183593473984689836487345132

theorem centre_mem : b₀ ∈ axis := by norm_num [b₀,axis]

/-- The extra tests at the rational boundary concern only the trial
function and the linear inverse. No assumption here concerns a minimum. -/
structure Central (g : ℝ → ℝ) : Prop where
  coarse : Trial a₀ b₀ g
  fine : Bound a₀ b₀ g 6.514 5.282 5.284
  boundary : |g b₀| ≤ 3.115e-44
  residual : ∀ t ∈ Icc b₀ 1, |a₀*g t + phi g t - 1| ≤ 2.225e-44
  mass_test : |mass a₀ g - centre| ≤ 2e-45

variable {a s x : ℝ} {g f v : ℝ → ℝ}

theorem Piece.integral_le (hp : Piece s v) (hs : s ∈ axis)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ t, |v t| ≤ C) : |∫ t, v t| ≤ 0.84*C := by
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hp.off]
  have H (t : ℝ) (_ : t ∈ Icc s 1) : ‖v t‖ ≤ C := by rw [Real.norm_eq_abs]; exact h t
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top H).trans
  obtain ⟨hl,hr⟩ := axis_bounds hs
  rw [Real.volume_real_Icc_of_le (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left (show 1-s ≤ 0.84 by linarith) hc]

namespace Central
variable (data : Central g)
include data

theorem improve (hf : Box b₀ 0.018 x f) (eq : Step a₀ b₀ g x f x f)
    {A B : ℝ} (ha : |x| ≤ A) (hb : ∀ t, |f t| ≤ B) :
    let E := 2.225e-44 + (A*B + 0.68*B*B)
    5.282 * |x| ≤ 3.115e-44 + 6.514*E ∧ ∀ t, |f t| ≤ 6.514*E + 5.284 * |x| := by
  let E := 2.225e-44 + (A*B + 0.68*B*B)
  have he : 0 ≤ E := by
    have := (abs_nonneg _).trans ha
    have := (abs_nonneg _).trans (hb 0)
    unfold E
    positivity
  have H (t : ℝ) (ht : t ∈ Icc b₀ 1) : |joint a₀ g x f t| ≤ E := by
    rw [eq.2 t ht]
    unfold rhs
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (data.residual t ht) (quad_bound hf.piece centre_mem ht.1 ha hb)
  obtain ⟨ls,lv⟩ := data.fine.control hf.piece he H
  rw [eq.1,abs_neg] at ls
  exact ⟨ls.trans (add_le_add_left data.boundary _),lv⟩

/-- Starting from the large rectangle, absorb a small linear multiple of
the unknown norm. The resulting quadratic error is already negligible. -/
theorem correct (hf : Box b₀ 0.018 x f) (eq : Step a₀ b₀ g x f x f) :
    |x| ≤ 3.34e-44 ∧ ∀ t, |f t| ≤ 3.22e-43 := by
  let S := Set.range (fun t ↦ |f t|)
  let D := sSup S
  have hb : BddAbove S := ⟨0.018,by rintro _ ⟨t,rfl⟩; exact hf.func _⟩
  have hd (t) : |f t| ≤ D := le_csSup hb ⟨t,rfl⟩
  have hd' : D ≤ 0.018 := csSup_le (range_nonempty _) (by
    rintro _ ⟨t,rfl⟩
    exact hf.func _)
  have hD : 0 ≤ D := (abs_nonneg _).trans (hd 0)
  have get {C : ℝ} (h : ∀ t, |f t| ≤ C) : D ≤ C :=
    csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact h t)
  obtain ⟨ls,lv⟩ := data.improve hf eq hf.scalar hd
  have l := get lv
  have slope := mul_le_mul_of_nonneg_left hd' hD
  have X : |x| ≤ 6e-43 := by linarith only [ls,l,slope]
  have Y : D ≤ 6e-43 := by linarith only [ls,l,slope]
  obtain ⟨u,v⟩ := data.improve hf eq X (fun t ↦ (hd t).trans Y)
  exact ⟨by linarith only [u],fun t ↦ by linarith only [u,v t]⟩

theorem error (p : Candidate a b₀ f) :
    |a-a₀| ≤ 3.34e-44 ∧ (∀ t, |f t - g t| ≤ 3.22e-43) ∧
    |mass a f - centre| ≤ 3.06e-43 := by
  obtain ⟨hb,he⟩ := data.coarse.to_fixed p
  obtain ⟨aerr,ferr⟩ := data.correct hb he
  refine ⟨aerr,ferr,?_⟩
  have integ := hb.piece.integral_le centre_mem (by norm_num : (0:ℝ) ≤ 3.22e-43) ferr
  rw [integral_sub' p.integrable data.fine.base.integrable] at integ
  have H := data.mass_test
  unfold mass at H ⊢
  obtain ⟨l₁,r₁⟩ := abs_le.mp aerr
  obtain ⟨l₂,r₂⟩ := abs_le.mp integ
  obtain ⟨l₃,r₃⟩ := abs_le.mp H
  apply abs_le.mpr
  constructor <;> linarith only [l₁,r₁,l₂,r₂,l₃,r₃]

end Central

theorem rounding {c : ℝ} (h : |c-centre| < 3.07e-43) :
    0 < c ∧ c ≤ 1.56101782110330 ∧ |c-printed| < 3.2e-43 ∧ |c^2-printedSq| < 1.3e-42 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  unfold centre at hl hr
  have hpos : 0 < c := by linarith
  refine ⟨hpos,by linarith,?_,?_⟩
  · unfold printed
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  unfold printedSq
  have lo : (1.56101782110329920343813586785035540358191931:ℝ) - 3.07e-43 < c :=
    by linarith
  have hi : c < (1.56101782110329920343813586785035540358191931:ℝ) + 3.07e-43 :=
    by linarith
  refine abs_lt.mpr ⟨?_,?_⟩
  · linarith only [pow_lt_pow_left₀ lo (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  · linarith only [pow_lt_pow_left₀ hi hpos.le (by decide : (2:ℕ) ≠ 0)]

end Ruler170.Stationary
#print axioms Ruler170.Stationary.Central.error
#print axioms Ruler170.Stationary.rounding
