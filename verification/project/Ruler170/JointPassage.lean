module

public import Ruler170.JointCut

/-! Tres orientaciones de los nudos y dos cortes por cada panel. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


inductive Passage
  | plus
  | minus
  | total

namespace Passage

def input : Passage → ℝ → ℝ → ℝ
  | .plus,x,y => x-y
  | .minus,x,y => y-x
  | .total,x,y => x+y

def mark : Passage → ℕ → ℝ → ℝ
  | .plus,n,y => y + Enclose.edge n
  | .minus,n,y => y + -Enclose.edge n
  | .total,n,y => Enclose.edge n - y

def speed : Passage → ℝ
  | .minus => -1
  | .plus => 1
  | .total => 1

def side (w : Passage) (n : ℕ) (y : ℝ) : Set ℝ :=
  match w with
  | .minus => Iic (w.mark n y)
  | _ => Ioi (w.mark n y)

variable (w : Passage) {x y a b : ℝ} {n : ℕ}

theorem input_mark (n : ℕ) (y : ℝ) : w.input (w.mark n y) y = Enclose.edge n := by
  cases w <;> simp only [input,mark] <;> ring

theorem mark_away (x : ℝ) (n : ℕ) : ∀ᵐ y ∂volume, x ≠ w.mark n y := by
  cases w
  · filter_upwards [volume.ae_ne (x-Enclose.edge n)] with y h
    exact fun e ↦ h (by rw [mark] at e; linarith only [e])
  · filter_upwards [volume.ae_ne (x+Enclose.edge n)] with y h
    exact fun e ↦ h (by rw [mark] at e; linarith only [e])
  filter_upwards [volume.ae_ne (Enclose.edge n-x)] with y h
  exact fun e ↦ h (by rw [mark] at e; linarith only [e])

theorem positions (e : x ≠ w.mark n y) :
    (x ∈ w.side n y ∧ Enclose.edge n < w.input x y) ∨
    (x ∉ w.side n y ∧ w.input x y < Enclose.edge n) := by
  cases w <;> simp only [side,mark,input,mem_Ioi,mem_Iic] at e ⊢ <;>
    rcases e.lt_or_gt with t|t
  · right; exact ⟨not_lt.mpr t.le,by linarith only [t]⟩
  · left; exact ⟨t,by linarith only [t]⟩
  · left; exact ⟨t.le,by linarith only [t]⟩
  · right; exact ⟨not_le.mpr t,by linarith only [t]⟩
  · right; exact ⟨not_lt.mpr t.le,by linarith only [t]⟩
  · left; exact ⟨t,by linarith only [t]⟩

theorem side_meas (n : ℕ) (y : ℝ) : MeasurableSet (w.side n y) := by
  cases w <;> first | exact measurableSet_Ioi | exact measurableSet_Iic

theorem side_eq {F D : ℝ → ℝ} (c : Continuous D) (d : ∀ t, HasDerivAt F (D t) t)
    (h : a ≤ b) (l : a ≠ w.mark n y) (r : b ≠ w.mark n y) :
    (w.side n y).indicator F b - (w.side n y).indicator F a =
    (∫ x in Ioc a b, (w.side n y).indicator D x) +
      hit a b (w.mark n y) * w.speed * F (w.mark n y) := by
  cases w
  · rw [speed,mul_one]; exact rise_cut c d h l r
  · rw [speed,mul_neg_one,neg_mul,← sub_eq_add_neg]; exact fall_cut c d h l r
  rw [speed,mul_one]; exact rise_cut c d h l r

def cell (p : Panel) (y : ℝ) := {x | w.input x y ∈ domain p}

theorem cell_eq {p : Panel} (v : p.valid = true) (F : ℝ → ℝ)
    (l : x ≠ w.mark p.l y) (r : x ≠ w.mark p.r y) :
    (w.cell p y).indicator F x =
    (w.side p.l y).indicator F x - (w.side p.r y).indicator F x := by
  have H := edge_lt.mpr (Enclose.valid _ v)
  rcases w.positions l with ⟨s,t⟩|⟨s,t⟩ <;> rcases w.positions r with ⟨m,f⟩|⟨m,f⟩
  · have E : x ∉ w.cell p y := by
      simp only [cell,mem_ofPred_eq,domain,hull]
      split
      · exact fun a ↦ f.not_ge a.2
      exact fun a ↦ f.not_ge a.2.le
    rw [indicator_of_notMem E,indicator_of_mem s,indicator_of_mem m,sub_self]
  · have E : x ∈ w.cell p y := by
      simp only [cell,mem_ofPred_eq,domain,hull]
      split
      · exact ⟨t.le,f.le⟩
      exact ⟨t.le,f⟩
    rw [indicator_of_mem E,indicator_of_mem s,indicator_of_notMem m,sub_zero]
  · exact (lt_asymm f (t.trans H)).elim
  have E : x ∉ w.cell p y := by
    simp only [cell,mem_ofPred_eq,domain,hull]
    split <;> exact fun a ↦ t.not_ge a.1
  rw [indicator_of_notMem E,indicator_of_notMem s,indicator_of_notMem m,sub_self]

end Passage

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @Passage.mark_away
#check @Passage.side_eq
#check @Passage.cell_eq
#print axioms Passage.mark_away
#print axioms Passage.side_eq
#print axioms Passage.cell_eq
