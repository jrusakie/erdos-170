module

public import Ruler170.TreeNine

/-!
# Cartesian coefficients from a chord and a disk at the same frequency

The disk centre is allowed to be real. We use this freedom to cancel
the nonrational components of a chord exactly. The resulting two
functions have prescribed coefficients. Only their price needs a
one-sided trigonometric calculation.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel Harmonic

/-- An operation on positive combinations. The price can be rounded down. -/
def Offer (p : Schedule) (Γ : Context) (F G : ℝ → ℝ) (price : ℝ) : Prop :=
  ∀ a : Rows p Γ, ∃ d : Rows p Γ, price + a.rhs ≤ d.rhs ∧
    (∀ f x, d.diff₁ f x = a.diff₁ f x - F x) ∧
    (∀ g x, d.diff₂ g x = a.diff₂ g x - G x)

variable {p : Schedule} {Γ : Context} {F G U V : ℝ → ℝ} {b q : ℝ}

theorem Offer.zero : Offer p Γ 0 0 0 := by
  intro a
  exact ⟨a,by simp,by simp,by simp⟩

theorem Offer.source {f g : Test} (s : Source p Γ f g b) {w : ℝ} (h : 0 ≤ w) :
    Offer p Γ (fun x ↦ w*f.val x) (fun x ↦ w*g.val x) (w*b) := by
  intro a
  exact ⟨a.prepend s w h,(a.prepend_rhs s w h).symm.le,a.prepend_left s w h,
    a.prepend_right s w h⟩

theorem Offer.add (a : Offer p Γ F G b) (d : Offer p Γ U V q) :
    Offer p Γ (fun x ↦ F x + U x) (fun x ↦ G x + V x) (b+q) := by
  intro m
  obtain ⟨z,h,j,k⟩ := d m
  obtain ⟨w,i,l,r⟩ := a z
  exact ⟨w,by linarith only [h,i],fun f x ↦ by rw [l,j]; ring,
    fun g x ↦ by rw [r,k]; ring⟩

theorem Offer.convert (a : Offer p Γ F G b) (left : ∀ x, F x = U x)
    (right : ∀ x, G x = V x) (pay : q ≤ b) : Offer p Γ U V q := by
  rw [← funext left,← funext right]
  intro m
  obtain ⟨d,h,x,y⟩ := a m
  exact ⟨d,(add_le_add_left pay _).trans h,x,y⟩

def planar (t X Y : ℝ) (x : ℝ) := X * c t x + Y * d t x

def axial (t C : ℝ) (x : ℝ) := C * score t x

theorem disk {t : ℝ} (ht : t ∈ p.freqs) (X Y : ℝ) {w : ℝ} (hw : 0 < w) :
    Offer p Γ (planar t X Y) (axial t w) (-w*box t - (X^2+Y^2)/(4*w)) := by
  apply (Offer.source (.disk ht (X/(2*w)) (Y/(2*w))) hw.le).convert
  · intro x
    change w*(2*(X/(2*w)*c t x + Y/(2*w)*d t x)) = X*c t x + Y*d t x
    field_simp
  · intro x; rfl
  apply le_of_eq
  field_simp
  ring

theorem chord {t a l h θ D : ℝ} (hl : 0 ≤ l) (hh : 0 < h) (ha : 0 ≤ a)
    (u : a = 0 ∨ Direction p Γ t (l^2) (h^2) θ D) :
    let σ := a*cos D/(l+h)
    Offer p Γ (planar t (a*cos θ) (a*sin θ)) (axial t (-σ)) (σ*(l*h+box t)) := by
  dsimp only
  rcases u with rfl | dir
  · convert (Offer.zero (p := p) (Γ := Γ)) using 1
    · ext x; simp [planar]
    · ext x; simp [axial]
    simp
  have e : Harmonic.scale (l^2) (h^2) = 1/(l+h) := by
    rw [Harmonic.scale,sqrt_sq hl,sqrt_sq hh.le]
  have z : Harmonic.center (l^2) (h^2) = 1/(l+h)*(l*h) := by
    rw [Harmonic.center,e,← mul_pow,sqrt_sq (mul_nonneg hl hh.le)]
  apply (Offer.source (.chord dir) ha).convert
  · intro x
    change a*(cos θ*c t x + sin θ*d t x) = _
    unfold planar
    ring
  · intro x
    change a*((-Harmonic.scale (l^2) (h^2)*cos D)*score t x) = _
    rw [e,axial]
    ring
  rw [z,e]
  exact le_of_eq (by ring)

theorem cartesian {t a l h θ D : ℝ} (ht : t ∈ p.freqs)
    (hl : 0 ≤ l) (hh : 0 < h) (ha : 0 ≤ a)
    (u : a = 0 ∨ Direction p Γ t (l^2) (h^2) θ D)
    (X Y C : ℝ) (hw : 0 < C+a*cos D/(l+h)) :
    let σ := a*cos D/(l+h)
    Offer p Γ (planar t X Y) (axial t C)
      (σ*l*h-C*box t-((X-a*cos θ)^2+(Y-a*sin θ)^2)/(4*(C+σ))) := by
  dsimp only
  apply ((chord hl hh ha u).add (disk ht (X-a*cos θ) (Y-a*sin θ) hw)).convert
  · intro x; unfold planar; ring
  · intro x; unfold axial; ring
  exact le_of_eq (by ring)

theorem price_mono {l h σ v x y C B X Y U q : ℝ} (hl : 0 ≤ l) (hh : 0 < h)
    (lo : v ≤ σ) (w : 0 < C+v) (dx : |x| ≤ X) (dy : |y| ≤ Y) (up : C*B ≤ U)
    (paid : X^2+Y^2 ≤ 4*(C+v)*(v*l*h-U-q)) :
    q ≤ σ*l*h-C*B-(x^2+y^2)/(4*(C+σ)) := by
  have pos := mul_pos (show (0:ℝ)<4 by norm_num) w
  have e := nonneg_of_mul_nonneg_right
    ((add_nonneg (sq_nonneg X) (sq_nonneg Y)).trans paid) pos
  have z : v*l*h-U-q ≤ σ*l*h-C*B-q :=
    sub_le_sub (sub_le_sub
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo hl) hh.le) up) le_rfl
  have P : 0 < 4*(C+σ) := by linarith only [lo,pos]
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ P,mul_comm _ (4*(C+σ))]
  have xx := pow_le_pow_left₀ (abs_nonneg _) dx 2
  have yy := pow_le_pow_left₀ (abs_nonneg _) dy 2
  rw [sq_abs] at xx yy
  exact (add_le_add xx yy).trans (paid.trans (mul_le_mul
    (by linarith only [lo]) z e P.le))

end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#check @cartesian
#print axioms cartesian
#print axioms price_mono
