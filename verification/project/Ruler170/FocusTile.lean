module

public import Ruler170.FocusFourth
public import Ruler170.FocusRotate

/-! La suma de los cargos se descuenta una sola vez. Las cuatro muestras
de cada celda comparten los pesos de interpolación. -/

@[expose] public section
open Real Set
namespace Ruler170.Focus
open Ruler170.Branches.Trees.Turn.Spline
noncomputable section

def place (j : ℕ) (v : ℝ) : ℝ := ((j:ℝ)+v)/1000

def score (a : ℕ → ℤ) (j : ℕ) (u v : ℝ) :=
  ink (a j) (a (j+1)) (a (j+2)) (a (j+3)) u v

namespace Tile

def Under (t : Tile) (f : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℤ, t.samples.Rep a ∧ ∀ j < 1000, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
    score a j u v ≤ (S:ℝ)*f (place j v)+t.cost

variable {f g : ℝ → ℝ} {a b : Tile} {z : ℕ → Word} {n k j : ℕ} {u v : ℝ}

theorem under_zero : zero.Under (fun _ ↦ 0) := by
  refine ⟨_,Word.rep_const 0,?_⟩
  intro j hj u v _ _ _
  simp [score,ink,zero]

theorem Under.add (p : a.Under f) (q : b.Under g) :
    (a.add b).Under (fun x ↦ f x + g x) := by
  obtain ⟨x,d,s⟩ := p
  obtain ⟨y,e,t⟩ := q
  refine ⟨_,d.add e,?_⟩
  intro j hj u v hu hv eq
  have h := add_le_add (s j hj u v hu hv eq) (t j hj u v hu hv eq)
  simp only [Tile.add,score,ink,Int.cast_add] at h ⊢
  linear_combination h

theorem under_collect {α : Type} {W : α → Tile} {F : α → ℝ → ℝ} {L : List α}
    (h : ∀ a ∈ L, (W a).Under (F a)) :
    (collect W L).Under (fun x ↦ (L.map (fun a ↦ F a x)).sum) := by
  induction L with
  | nil => simpa only [collect,List.foldr_nil,List.map_nil,List.sum_nil] using under_zero
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).add (ih (fun u b ↦ h u (List.mem_cons_of_mem _ b)))

theorem Under.clear (p : a.Under f) :
    ∃ x, (a.samples.sub (.const a.cost)).Rep x ∧
      ∀ j < 1000, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
        score x j u v ≤ (S:ℝ)*f (place j v) := by
  obtain ⟨x,d,s⟩ := p
  refine ⟨_,d.sub (Word.rep_const a.cost),?_⟩
  intro j hj u v hu hv eq
  have w := s j hj u v hu hv eq
  simp only [score,ink,Int.cast_sub] at w ⊢
  linear_combination w - (a.cost:ℝ)*eq

theorem Under.bound (p : a.Under f) (b : a.paid n z = true) (h : j < 1000) (t : k < 4)
    {w : ℤ} (r : Reads (z k) j w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : u+v=1) (l : (k:ℝ) ≤ 4*v) (i : 4*v ≤ (k:ℝ)+1) :
    0 ≤ (S:ℝ)*f (place j v)+w := by
  obtain ⟨x,d,s⟩ := p.clear
  exact (inspect_nonneg d h t b r e l i).trans (add_le_add_left (s j h u v hu hv e) _)

end Tile
end
end Ruler170.Focus
open Ruler170.Focus
#print axioms Tile.Under.bound
#print axioms Tile.under_collect
