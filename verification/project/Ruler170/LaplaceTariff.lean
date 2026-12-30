module

public import Ruler170.LaplaceExtra

/-! Coste de las cuatro proyecciones amortiguadas y de la masa en la ventana. -/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Even Ruler170.Branches.Trees.CosInt SparseRulers

namespace Extra

abbrev Coeff := ℤ × ℤ
def fee (p : Coeff) (r : ℤ) := (|p.1|+|p.2|)*r

structure Tariff where
  a : Coeff
  b : Coeff
  c : Coeff
  d : Coeff
  w : ℤ

def Tariff.cost (p : Tariff) (r : ℤ) :=
  fee p.a 97 + fee p.b 194 + fee p.c 399 + fee p.d r

def Tariff.panel (p : Tariff) : Panel :=
  plus (plus (plus (plus (projCode data1.rx data1.ry p.a.1 p.a.2 11)
    (projCode data2.rx data2.ry p.b.1 p.b.2 18))
    (projCode data3.rx data3.ry p.c.1 p.c.2 24))
    (projCode data4.rx data4.ry p.d.1 p.d.2 30)) (leftCode p.w)

def Tariff.pays (p : Tariff) (k r v u : ℤ) :=
  decide (p.cost r + max p.w 0 * v + min p.w 0 * 5000 < 10000*(k+u))

noncomputable section

def Above (μ : Measure ℝ) (v : ℤ) : Prop := (v:ℝ) < 10000*μ.real (Ico 0 0.1)

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem widen {k l h a b : ℕ} (e : Land μ ⟨k,l,h⟩) (z : l ≤ h)
    (r : a ≤ l) (t : h ≤ b) : Land μ ⟨k,a,b⟩ := by
  obtain ⟨x,p,m⟩ := e.1
  obtain ⟨i,j⟩ := (Slice.contains (s := ⟨k,l,h⟩) z).mp m
  have g : (a:ℝ) ≤ l := by exact_mod_cast r
  have q : (h:ℝ) ≤ b := by exact_mod_cast t
  exact ⟨⟨x,p,(Slice.contains (s := ⟨k,a,b⟩) (r.trans (z.trans t))).mpr
    ⟨by linarith only [g,i],by linarith only [q,j]⟩⟩,e.2⟩

variable (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hL : LeftMass μ)

include hf hc hL

theorem west {l h : ℕ} (e : Land μ ⟨18,l,h⟩)
    (s : 2200 ≤ l ∧ l ≤ h ∧ h ≤ 3200) :
    ‖Q μ (point b4)‖ ≤ ((455:ℤ):ℝ)/10000 := by
  have k := west4_split hf hc hL (widen e s.2.1 s.1 s.2.2)
  exact k.2.trans (by norm_num)

theorem both : ‖Q μ (point b4)‖ ≤ ((659:ℤ):ℝ)/10000 :=
  (fourth_split hf hc hL).2.trans (by norm_num)

theorem Tariff.quoted (p : Tariff) {r : ℤ} (h : ‖Q μ (point b4)‖ ≤ (r:ℝ)/10000) :
    Joint μ p.panel (flatPanel (.const 0))
      ((p.cost r:ℝ)/10000 + (p.w:ℝ)*μ.real (Ico 0 0.1)) := by
  have t : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hf.1
  have z := ((((Quote.box Laplace.ok1 (valid Laplace.ok1 data1_ok) limit1 (by decide)
    t p.a.1 p.a.2 (first_split hf hc hL).2.le).add
    (Quote.box Laplace.ok2 (valid Laplace.ok2 data2_ok) limit2 (by decide)
    t p.b.1 p.b.2 (second_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok3 (valid Laplace.ok3 data3_ok) limit3 (by decide)
    t p.c.1 p.c.2 (third_split hf hc hL).2.le)).add
    (Quote.box Laplace.ok4 (valid Laplace.ok4 data4_ok) limit4 (by decide)
    t p.d.1 p.d.2 h)).add (Quote.left_mass p.w)
  refine ⟨_,_,z,Quote.zero,?_⟩
  simp only [cost,fee,Int.cast_add,Int.cast_mul,Int.cast_abs,Int.cast_ofNat]
  exact le_of_eq (by ring)

omit hf hc [IsFiniteMeasure μ] in
theorem Tariff.above {p : Tariff} {k r v u : ℤ} (h : p.pays k r v u = true)
    (h₁ : (k:ℝ) ≤ (p.cost r:ℝ)/10000 + (p.w:ℝ)*μ.real (Ico 0 0.1) - (u:ℝ)) :
    Above μ v := by
  have z : (p.cost r:ℝ) + max (p.w:ℝ) 0 * v + min (p.w:ℝ) 0 * 5000 < 10000*((k:ℝ)+u) :=
    by exact_mod_cast (of_decide_eq_true h)
  by_contra e
  have w : 10000 * μ.real (Ico 0 0.1) ≤ v := le_of_not_gt e
  rcases le_total 0 (p.w:ℝ) with l|l
  · rw [max_eq_left l,min_eq_right l] at z
    linarith only [h₁,z,mul_le_mul_of_nonneg_left w l]
  rw [max_eq_right l,min_eq_left l] at z
  change 0.5 ≤ μ.real (Ico 0 0.1) at hL
  linarith only [h₁,z,mul_le_mul_of_nonpos_left hL l]

end
end Extra
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace.Extra
#check @Tariff.quoted
#check @Tariff.above
#print axioms west
#print axioms Tariff.quoted
#print axioms Tariff.above
