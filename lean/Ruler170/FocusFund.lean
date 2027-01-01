module

public import Ruler170.FocusCash
public import Ruler170.FocusAtom

/-! De la desigualdad por cuarto a la integral real. El coste de los tonos,
los escalones y los posibles términos polinómicos se tratan por separado. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers

def combine (p q : Quad) : Quad :=
  ⟨p.a.add q.a,p.b.add q.b,p.c.add q.c,p.d.add q.d⟩

def assess (q : Quad) (n : ℕ) (w : Steps) (l : ℤ) : Bool :=
  let z := w.charged l
  checkAt n q 0 (z 0) && checkAt n q 1 (z 1) &&
    checkAt n q 2 (z 2) && checkAt n q 3 (z 3)

def Tile.cleared (t : Tile) := t.samples.sub (.const t.cost)

noncomputable section

def Fund (μ : Measure ℝ) (t : Tile) (r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ r ∧ t.Under f

def Board (b : Bool) (μ : Measure ℝ) (q : Quad) (r : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ r ∧
    ∀ (j i : ℕ) (u v : ℝ), j < 1000 → i < 4 → 0 ≤ u → 0 ≤ v → u+v=1 →
      Slot b (place j v) (4*j+i) →
      ∃ y : ℝ, q.Value j u v y ∧ y ≤ 6*(S:ℝ)*f (place j v)

variable {b : Bool} {μ : Measure ℝ} {w : Steps} {q p : Quad} {a t : Tile}
  {l : ℤ} {n : ℕ} {u v r s : ℝ}

theorem Fund.join (h : Fund μ a r) (k : Fund μ t s) : Fund μ (a.add t) (r+s) := by
  obtain ⟨f,i,j,x⟩ := h
  obtain ⟨g,i',j',x'⟩ := k
  refine ⟨fun z ↦ f z+g z,i.add i',?_,x.add x'⟩
  rw [integral_add i i']
  exact add_le_add j j'

theorem Fund.total {α : Type} {L : List α} {F : α → Tile} {V : α → ℝ}
    (h : ∀ a ∈ L, Fund μ (F a) (V a)) : Fund μ (Tile.collect F L) (L.map V).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact ⟨fun _ ↦ 0,integrable_zero _ _ _,by simp,Tile.under_zero⟩
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).join (ih (fun u c ↦ h u (List.mem_cons_of_mem _ c)))

theorem Fund.board (h : Fund μ t r) (b : Bool) (g : t.cleared.good = true) :
    Board b μ (curve t.cleared) r := by
  obtain ⟨f,i,j,h⟩ := h
  obtain ⟨x,d,s⟩ := h.clear
  refine ⟨f,i,j,?_⟩
  intro k a u v hk _ hu hv e _
  refine ⟨_,curve_value d g hk e,?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s k hk u v hu hv e) (by norm_num)

theorem Quad.Value.add {j : ℕ} (a : p.Value j u v r) (d : q.Value j u v s) :
    (combine p q).Value j u v (r+s) := by
  obtain ⟨_,_,_,_,h,rfl⟩ := a
  obtain ⟨_,_,_,_,k,rfl⟩ := d
  have E : (combine p q).Entry j _ _ _ _ := ⟨h.ha.add k.ha,h.hb.add k.hb,h.hc.add k.hc,h.hd.add k.hd⟩
  refine ⟨_,_,_,_,E,?_⟩
  push_cast
  ring

theorem Board.join (h : Board b μ p r) (k : Board b μ q s) :
    Board b μ (combine p q) (r+s) := by
  obtain ⟨f,i,j,x⟩ := h
  obtain ⟨g,i',j',x'⟩ := k
  refine ⟨fun z ↦ f z+g z,i.add i',?_,?_⟩
  · rw [integral_add i i']
    exact add_le_add j j'
  intro m a U V hm ha hu hv e c
  obtain ⟨_,h₁,d⟩ := x m a U V hm ha hu hv e c
  obtain ⟨_,h₂,d'⟩ := x' m a U V hm ha hu hv e c
  exact ⟨_,h₁.add h₂,by rw [mul_add]; exact add_le_add d d'⟩

theorem Board.lower [IsFiniteMeasure μ] (supp : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (h : Board b μ q r) (d : Cash b μ w s) (g : assess q n w l = true) :
    μ.real univ*l ≤ r+s := by
  obtain ⟨f,i,y,x⟩ := h
  obtain ⟨k,c,o,e⟩ := d
  have A : ∀ᵐ z ∂μ, (l:ℝ) ≤ f z+k z := by
    filter_upwards [supp] with z hz
    obtain ⟨m,M⟩ := assigned b hz
    obtain ⟨j,a,U,V,hj,ha,rfl,hu,hv,eq,left,right,rfl⟩ := M.place_at
    obtain ⟨d,P,B⟩ := x j a U V hj ha hu hv eq M
    obtain ⟨t,u,v⟩ := e _ _ _ ha M
    have I : checkAt n q a (w.charged l a) = true := by
      simp only [assess,Bool.and_eq_true] at g
      interval_cases a
      · exact g.1.1.1
      · exact g.1.1.2
      · exact g.1.2
      · exact g.2
    have R : Reads (w.charged l a) j ((S:ℤ)*(t-l)) :=
      (u.sub (aligned (Word.rep_const l) j)).scale S
    have Z := ((P.quarter eq ha).offset (R.scale 384) (by ring)).nonneg hj I
      (sub_nonneg.mpr right) (sub_nonneg.mpr left)
    push_cast at Z
    apply le_of_mul_le_mul_left _ spos
    linear_combination B/6+Z/384+(S:ℝ)*v
  have G := integral_mono_ae (integrable_const _) (i.add c) A
  rw [integral_const,smul_eq_mul,Pi.add_def,integral_add i c] at G
  exact G.trans (add_le_add y o)

theorem Fund.lower [IsFiniteMeasure μ] (supp : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)
    (h : Fund μ t r) (d : Cash b μ w s) (g : t.paid n (w.charged l) = true) :
    μ.real univ*l ≤ r+s := by
  simp only [Tile.paid,inspect,Bool.and_eq_true] at g
  exact Board.lower supp (h.board b g.1.1.1.1) d (n := n)
    (by simp only [assess,Bool.and_eq_true]; exact ⟨⟨⟨g.1.1.1.2,g.1.1.2⟩,g.1.2⟩,g.2⟩)

end
end Ruler170.Focus
open Ruler170.Focus
#print axioms Board.lower
#print axioms Fund.lower
