module

public import Ruler170.FocusView

/-! Una desigualdad por tono, que combina a la vez la parte lineal
y el cuadrado del módulo. La dirección del vector puede ser arbitraria. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

abbrev Atlas := ℕ → Zone

def Valid (μ : Measure ℝ) (A : Atlas) : Prop :=
  ∀ k, (A k).Inside ((col k).view μ)

structure Mode where
  k : ℕ
  v : Vec
  c : ℤ
  witness : Option ℤ

namespace Mode

def ok (A : Atlas) (m : Mode) : Bool :=
  match m.witness with
  | none => decide (0 < m.c)
  | some d => Vec.slope (A m.k).p (A m.k).q m.v d

def price (A : Atlas) (m : Mode) : ℤ :=
  (match m.witness with
  | none => disk m.v m.c
  | some d => radial m.c d (A m.k).l (A m.k).h) + (col m.k).refund m.c

def left (m : Mode) := (col m.k).front (-m.v.x) (-m.v.y)
def right (m : Mode) := (col m.k).back (-m.c)
def credit (A : Atlas) (L : List Mode) := (L.map (price A)).sum

end Mode

noncomputable section

def Bundle (μ : Measure ℝ) (a b : Tile) (r : ℝ) : Prop :=
  ∃ x y, Fund μ a x ∧ Fund (fold μ) b y ∧ x+y ≤ r

variable {μ : Measure ℝ} {a b d e : Tile} {s t : ℝ} {A : Atlas}

theorem Fund.empty (μ : Measure ℝ) : Fund μ .zero 0 :=
  ⟨fun _ ↦ 0,integrable_zero _ _ _,by simp,Tile.under_zero⟩

theorem Bundle.zero : Bundle μ .zero .zero 0 :=
  ⟨_,_,Fund.empty _,Fund.empty _,by simp⟩

theorem Bundle.join (u : Bundle μ a b s) (v : Bundle μ d e t) :
    Bundle μ (a.add d) (b.add e) (s+t) := by
  obtain ⟨_,_,h,i,j⟩ := u
  obtain ⟨_,_,p,q,r⟩ := v
  exact ⟨_,_,h.join p,i.join q,by linarith only [j,r]⟩

variable [IsFiniteMeasure μ]

namespace Mode

theorem bound (hf : Feasible μ) (U : Valid μ A) {m : Mode} (h : ok A m = true) :
    (price A m:ℝ) ≤ m.v.lin ((col m.k).view μ) + (m.c:ℝ)*(col m.k).shade μ := by
  have B := Col.refund_le (col_ok m.k) m.c
  have F := (col m.k).power_eq hf
  unfold price
  rw [Int.cast_add]
  unfold ok at h
  cases E : m.witness with
  | none =>
    rw [E,decide_eq_true_eq] at h
    have H := disk_le m.v h ((col m.k).view μ)
    rw [F] at H
    exact (add_le_add H B).trans (le_of_eq (by ring))
  | some t =>
    rw [E] at h
    have H := sector_le (c := m.c) (U m.k) h
    rw [F] at H
    exact (add_le_add H B).trans (le_of_eq (by ring))

theorem paid (hf : Feasible μ) (U : Valid μ A) {m : Mode} (h : ok A m = true) :
    Bundle μ m.left m.right (-(price A m:ℝ)) := by
  refine ⟨_,_,Col.main_fund hf _ (col_ok m.k) m.v.opp,
    Col.side_fund μ _ (col_ok m.k) (-m.c),?_⟩
  rw [Vec.opp_lin,Int.cast_neg,neg_mul,← neg_add]
  exact neg_le_neg (bound hf U h)

theorem collected (hf : Feasible μ) (U : Valid μ A) {L : List Mode}
    (h : L.all (ok A) = true) :
    Bundle μ (Tile.collect left L) (Tile.collect right L) (-(credit A L:ℝ)) := by
  induction L with
  | nil =>
    simp only [credit,List.map_nil,List.sum_nil,Int.cast_zero,neg_zero]
    exact Bundle.zero
  | cons a t ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    simp only [credit,List.map_cons,List.sum_cons,Int.cast_add,neg_add]
    exact (paid hf U h.1).join (ih h.2)

end Mode

end
end Ruler170.Focus
open Ruler170.Focus
#check @Mode.collected
#print axioms Mode.bound
#print axioms Mode.collected
