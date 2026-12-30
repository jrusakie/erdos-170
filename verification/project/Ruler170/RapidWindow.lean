module

public import Ruler170.RapidGrid

/-! Ventana y recorte del ensayo. Los límites de la referencia se verifican a ambos lados. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

open Ruler170.Stationary
namespace Grid

def modelRow (b : Grid) : Chart :=
  ⟨1000*(2*b.d)^5,by have := b.hd; positivity,[(0,qpoly (-3*b.d) 6 (2*b.d))]⟩

def highRow : Chart := ⟨10000,by decide,[(0,[15959])]⟩

theorem model_val (b : Grid) {x : ℝ} (h : 0 ≤ x) :
    b.value b.modelRow x = quintic (3*x-3/2) := by
  have P := b.pos
  have a : (0:ℝ) ≤ b.d*x := mul_nonneg P.le h
  simp only [value,modelRow,Chart.val,lines_cons,lines_nil,add_zero,ray,
    Int.cast_zero,ite_eq_left a]
  rw [eval_poly _ _ _ _ (3*x-3/2) (by push_cast; ring)]
  push_cast
  field_simp

theorem high_val (b : Grid) {x : ℝ} (h : 0 ≤ x) :
    b.value highRow x = 1.5959 := by
  have a : (0:ℝ) ≤ b.d*x := mul_nonneg b.pos.le h
  norm_num [value,highRow,Chart.val,lines_cons,lines_nil,ray,a,eval]

def window (b : Grid) (g : Chart) (n : ℕ) (l r : ℤ) : Bool :=
  decide (b.front ≤ 0.1602 ∧ 10000*l = 1602*b.d ∧ 10000*r = 8398*b.d) &&
    g.bounded n b.s l 0.001 &&
    (g.sub b.modelRow).bounded n l r 0.001 &&
    (g.sub highRow).bounded n r b.d 0.001

theorem close {b : Grid} {g : Chart} {n : ℕ} {l r : ℤ}
    (h : b.window g n l r = true) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |b.inside g x - model x| ≤ 0.001 := by
  simp only [window,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,u,v⟩,lo⟩,mid⟩,hi⟩ := h
  have A : (b.front:ℝ) ≤ 0.1602 := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr a
  have L : (l:ℝ) = b.d*0.1602 := by
    have H : 10000*(l:ℝ) = 1602*b.d := by exact_mod_cast u
    linarith only [H]
  have R : (r:ℝ) = b.d*0.8398 := by
    have H : 10000*(r:ℝ) = 8398*b.d := by exact_mod_cast v
    linarith only [H]
  by_cases a : (b.front:ℝ) ≤ x
  · rw [b.on_grid g ⟨a,hx.2⟩,model]
    split
    · next q =>
      rw [sub_zero]
      have k := Chart.bound lo ⟨(b.le x).mpr a,by rw [L]; exact mul_le_mul_of_nonneg_left q.le b.pos.le⟩
      simpa only [Rat.cast_ofScientific] using k
    · next q =>
      split
      · next t =>
        have k := Chart.bound hi (x:=b.d*x) ⟨by rw [R]; exact mul_le_mul_of_nonneg_left t.le b.pos.le,
          by rw [Int.cast_natCast]; simpa using mul_le_mul_of_nonneg_left hx.2 b.pos.le⟩
        rw [Chart.sub_val] at k
        change |g.val (b.d*x) - b.value highRow x| ≤ _ at k
        rw [b.high_val hx.1] at k
        simpa only [Rat.cast_ofScientific] using k
      · next t =>
        have k := Chart.bound mid (x:=b.d*x) ⟨by rw [L]; exact mul_le_mul_of_nonneg_left (le_of_not_gt q) b.pos.le,
          by rw [R]; exact mul_le_mul_of_nonneg_left (le_of_not_gt t) b.pos.le⟩
        rw [Chart.sub_val] at k
        change |g.val (b.d*x) - b.value b.modelRow x| ≤ _ at k
        rw [b.model_val hx.1] at k
        simpa only [Rat.cast_ofScientific] using k
  have e : x ∉ Icc (b.front:ℝ) 1 := fun m ↦ a m.1
  rw [inside,indicator_of_notMem e,model,ite_eq_left ((lt_of_not_ge a).trans_le A)]
  norm_num

theorem limits (b : Grid) {x : ℝ} (h : x ∈ Icc (b.front:ℝ) 1) :
    (b.d:ℝ)*x ∈ Icc (b.s:ℝ) (↑(b.d:ℤ)) :=
  ⟨(b.le x).mpr h.1,by rw [Int.cast_natCast]; simpa using mul_le_mul_of_nonneg_left h.2 b.pos.le⟩

theorem bounded {b : Grid} {g : Chart} {n : ℕ} {z : ℚ}
    (h : g.bounded n b.s b.d z = true) (hz : 0 ≤ z) :
    Piece b.front (b.inside g) ∧ ∀ x, |b.inside g x| ≤ (z:ℝ) := by
  have A : ∀ x ∈ Icc (b.front:ℝ) 1, |b.value g x| ≤ (z:ℝ) :=
    fun _ e ↦ Chart.bound h (b.limits e)
  refine ⟨b.vector g z A hz, fun x ↦ ?_⟩
  by_cases t : x ∈ Icc (b.front:ℝ) 1
  · rw [inside,indicator_of_mem t]
    exact A x t
  rw [inside,indicator_of_notMem t,abs_zero]
  exact_mod_cast hz

end Grid

end Ruler170.Rapid
#print axioms Ruler170.Rapid.Grid.close
#print axioms Ruler170.Rapid.Grid.bounded
