module

public import Ruler170.FocusEndpoint
public import Ruler170.FocusSized

/-! Del arco centrado a dos rayos enteros que contienen toda la imagen.
El origen satisface ambas desigualdades aun sin una fase distinguida. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

open Ruler170.Branches.Trees.Turn Ruler170.Branches.Trees.Even
open Ruler170.Localization.Drift Ruler170.Exact Ruler170.Stationary Laplace.Extra

def Vec.leftNormal (p : Vec) : Vec := ⟨-p.y,p.x⟩
def Vec.rightNormal (p : Vec) : Vec := ⟨p.y,-p.x⟩

def around (p : Vec) (d k : ℕ) := accepts p (500*d+k*D) (1000*D)

theorem around_ok {p : Vec} {t : Col} {k : ℕ} (a : around p t.p k = true) :
    0 ≤ p.lin (rot (t.rate/2+(k:ℝ)/1000)) := by
  have E := accepts_ok a
  rw [show ((↑(500*t.p+k*D:ℕ):ℝ)/↑(1000*D:ℕ)) = t.rate/2+(k:ℝ)/1000 by
    unfold Col.rate
    push_cast
    have d := dpos
    field_simp
    ring] at E
  exact E

theorem det_add (p : Vec) (x y : ℝ) :
    p.det (rot (x+y)) = p.det (rot x)*cos y+p.lin (rot x)*sin y := by
  simp only [Vec.det,Vec.lin,rot,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,sin_add,cos_add]
  ring

theorem inside_arc {μ : Measure ℝ} [IsFiniteMeasure μ] {k a b : ℕ} {t : Col} {p q : Vec}
    (hf : Feasible μ) (e : InArc μ ⟨k,a,b⟩) (w : t.rate = angle k)
    (i : a ≤ b) (j : b ≤ a+1500)
    (l : around p t.p a = true) (m : around p.leftNormal t.p a = true)
    (r : around q t.p b = true) (n : around q.rightNormal t.p b = true) :
    0 ≤ p.det (t.view μ) ∧ q.det (t.view μ) ≤ 0 := by
  obtain ⟨x,ph,hx⟩ := e
  have h : (a:ℝ)/1000 ≤ x ∧ x ≤ (b:ℝ)/1000 :=
    (Slice.contains (s := ⟨k,a,b⟩) i).mp hx
  have v : phase μ t.rate x := w.symm ▸ (show phase μ (angle k) x from ph)
  obtain ⟨s,hs,eq⟩ := view_phase hf v
  have d : (b:ℝ) ≤ a+1500 := by exact_mod_cast j
  have cn (y : ℝ) (u : 0 ≤ y) (z : y ≤ 1.5) : 0 ≤ cos y ∧ 0 ≤ sin y :=
    ⟨cos_nonneg_of_mem_Icc ⟨by linarith only [u,Real.pi_pos],
      by linarith only [z,Real.pi_gt_three]⟩,sin_nonneg_of_nonneg_of_le_pi u
        (by linarith only [z,Real.pi_gt_three])⟩
  have u := cn (x-(a:ℝ)/1000) (sub_nonneg.mpr h.1) (by linarith only [d,h.2])
  have z := cn ((b:ℝ)/1000-x) (sub_nonneg.mpr h.2) (by linarith only [d,h.1])
  have lp := around_ok (t:=t) m
  have rq := around_ok (t:=t) n
  simp only [Vec.leftNormal,Vec.rightNormal,Vec.lin,Int.cast_neg] at lp rq
  have lp' : 0 ≤ p.det (rot (t.rate/2+(a:ℝ)/1000)) := by
    unfold Vec.det
    linarith only [lp]
  have rq' : q.det (rot (t.rate/2+(b:ℝ)/1000)) ≤ 0 := by
    unfold Vec.det
    linarith only [rq]
  have mul (v : Vec) : v.det (t.view μ) = s*v.det (rot (t.rate/2+x)) := by
    rw [eq,Vec.det,Vec.det,Complex.im_ofReal_mul,Complex.re_ofReal_mul]
    ring
  rw [mul,mul]
  constructor
  · apply mul_nonneg hs
    rw [show t.rate/2+x = t.rate/2+(a:ℝ)/1000+(x-a/1000) by ring,det_add]
    exact add_nonneg (mul_nonneg lp' u.1) (mul_nonneg (around_ok (t:=t) l) u.2)
  · apply mul_nonpos_of_nonneg_of_nonpos hs
    rw [show t.rate/2+x = t.rate/2+(b:ℝ)/1000 + -(b/1000-x) by ring,det_add,cos_neg,sin_neg]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg rq' z.1)
      (mul_nonpos_of_nonneg_of_nonpos (around_ok (t:=t) r) (neg_nonpos.mpr z.2))

def p9 : Vec := ⟨96736004796509,-25340587522979⟩
def q9 : Vec := ⟨85574838035907,51739222018971⟩
def p15 : Vec := ⟨99971846991613,2372721872749⟩
def q15 : Vec := ⟨4704930551214,99889256822284⟩

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem rays9 (h : Marked Short.answer μ) :
    0 ≤ p9.det ((col 9).view μ) ∧ q9.det ((col 9).view μ) ≤ 0 := by
  have d : (col 9).p = 910643272211804580 := by decide +kernel
  apply inside_arc (k:=18) (a:=2200) (b:=3000) h.feasible h.angle.1
  · norm_num [Col.rate,d,D,angle,freq]
  all_goals decide +kernel

theorem rays15 (h : Marked Short.answer μ) :
    0 ≤ p15.det ((col 15).view μ) ∧ q15.det ((col 15).view μ) ≤ 0 := by
  have d : (col 15).p = 1517738787019674300 := by decide +kernel
  apply inside_arc (k:=30) (a:=2023) (b:=3523) h.feasible h.turn
  · norm_num [Col.rate,d,D,angle,freq]
  all_goals decide +kernel

#check @rays9
#check @rays15
#print axioms rays9
#print axioms rays15
end Ruler170.Focus
