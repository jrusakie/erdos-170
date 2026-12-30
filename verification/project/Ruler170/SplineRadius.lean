module

public import Ruler170.SplineCargo

/-! Coste euclídeo entero de una proyección sobre un disco. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra

def sq (p : Coeff) := p.1^2+p.2^2

def next (p : Coeff) (r : ℤ) := (r^2+sq p)/(2*r)+1

def upper (p : Coeff) : ℕ → ℤ
  | 0 => |p.1|+|p.2|+1
  | n+1 => next p (upper p n)

def price (p : Coeff) := upper p 4

theorem upper_pos (p : Coeff) (n : ℕ) : 0 < upper p n := by
  induction n with
  | zero => rw [upper]; positivity
  | succ n ih =>
    rw [upper,next]
    have w := Int.ediv_nonneg
      (show 0 ≤ (upper p n)^2+sq p by unfold sq; positivity)
      (show 0 ≤ 2*upper p n by positivity)
    exact add_pos_of_nonneg_of_pos w (by decide)

theorem sq_le (p : Coeff) : (p.1:ℝ)^2 + (p.2:ℝ)^2 ≤ (price p:ℝ)^2 := by
  let r := upper p 3
  have P : 0 < r := upper_pos p _
  have g : 0 < (2:ℤ)*r := by positivity
  have c := (Rate.floor (r^2 + sq p) g).2
  rw [div_lt_iff₀ (by exact_mod_cast g)] at c
  have e : price p = (r^2+sq p)/(2*r)+1 := rfl
  rw [← Int.cast_one,← Int.cast_add,← e] at c
  unfold sq at c
  push_cast at c
  linarith only [c,sq_nonneg ((price p:ℝ)-r)]

def rateCost (p : Tariff) (r : ℤ) :=
  price p.a * 97 + price p.b * 194 + price p.c * 399 + price p.d * r

def disc (b : Gaussian) (t : Ruler170.Harmonic.Laplace.Trace) (p : Coeff) :=
  dampCode b t.rx t.ry p.1 p.2

def four (p : Tariff) :=
  ((((disc b1 data1 p.a).add (disc b2 data2 p.b)).add (disc b3 data3 p.c)).add
    (disc b4 data4 p.d)).add (.line (leftCode p.w))

noncomputable section

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem disc_cost {b : Gaussian} {t : Ruler170.Harmonic.Laplace.Trace}
    (f : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (a : Allowed b) (v : t.Valid b) (p : Coeff)
    {r : ℝ} (h : ‖Q μ (point b)‖ ≤ r) :
    ∃ F : Test, (disc b t p).Under F.val ∧ action μ F ≤ (price p:ℝ)*r := by
  have nn : (0:ℝ) ≤ price p := by exact_mod_cast (upper_pos p 4).le
  refine ⟨_,reverse_under a v p.1 p.2,?_⟩
  rw [view_Q f]
  exact (plane_bound nn (sq_le p) _).trans (mul_le_mul_of_nonneg_left h nn)

theorem four_cost (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hL : LeftMass μ) (p : Tariff) {r : ℤ} (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000) :
    Twin μ (four p) nilTrack ((rateCost p r:ℝ)/10000 + (p.w:ℝ)*μ.real (Ico 0 0.1)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  obtain ⟨F,u,a⟩ := disc_cost t Laplace.ok1 (Laplace.valid Laplace.ok1 data1_ok)
    p.a (first_split hf hc hL).2.le
  obtain ⟨G,v,b⟩ := disc_cost t Laplace.ok2 (Laplace.valid Laplace.ok2 data2_ok)
    p.b (second_split hf hc hL).2.le
  obtain ⟨H,w,c⟩ := disc_cost t Laplace.ok3 (Laplace.valid Laplace.ok3 data3_ok)
    p.c (third_split hf hc hL).2.le
  obtain ⟨K,y,d⟩ := disc_cost t Laplace.ok4 (Laplace.valid Laplace.ok4 data4_ok) p.d h
  obtain ⟨L,l,m⟩ := Quote.left_mass (μ := μ) p.w
  apply Twin.on_left (f := F+G+H+K+L) ((((u.add v).add w).add y).add (Track.linear l))
  simp only [map_add,rateCost,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linarith only [a,b,c,d,m]

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @four_cost
#print axioms sq_le
#print axioms disc_cost
#print axioms four_cost
