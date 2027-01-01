module

public import Ruler170.FocusPartition

/-! Una cuenta de escalones da simultáneamente una cota sobre su integral
y una lectura puntual en todos los cuartos pertinentes de las mil celdas. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
abbrev Steps := ℕ → Word

namespace Steps

def prefixCode (k : ℕ) (a : ℤ) : Steps :=
  fun i ↦ .scale a (.below ((k+3-i)/4))

def join (z w : Steps) : Steps := fun i ↦ (z i).add (w i)

def interval (l r : ℕ) (a : ℤ) : Steps :=
  join (prefixCode r a) (prefixCode l (-a))

def fixed (x : ℤ) : Steps := fun _ ↦ .const x

def total {α : Type} (f : α → Steps) (L : List α) : Steps :=
  fun i ↦ Word.collect (fun x ↦ f x i) L

def charged (w : Steps) (l : ℤ) : Steps :=
  fun i ↦ .scale S ((w i).sub (.const l))

end Steps

noncomputable section

def Cash (b : Bool) (μ : Measure ℝ) (w : Steps) (v : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ v ∧
    ∀ (x : ℝ) (j i : ℕ), i < 4 → Slot b x (4*j+i) →
      ∃ y : ℤ, Reads (w i) j y ∧ (y:ℝ) ≤ f x

namespace Cash
open Steps

variable {b : Bool} {μ : Measure ℝ} [IsFiniteMeasure μ] {w z : Steps} {u v : ℝ}

omit [IsFiniteMeasure μ] in
theorem relax (h : Cash b μ w u) (e : u ≤ v) : Cash b μ w v := by
  obtain ⟨f,i,j,s⟩ := h
  exact ⟨f,i,j.trans e,s⟩

omit [IsFiniteMeasure μ] in
theorem join (h : Cash b μ w u) (k : Cash b μ z v) :
    Cash b μ (w.join z) (u+v) := by
  obtain ⟨f,i,j,s⟩ := h
  obtain ⟨g,i',j',s'⟩ := k
  refine ⟨fun x ↦ f x+g x,i.add i',?_,?_⟩
  · rw [integral_add i i']
    exact add_le_add j j'
  intro x r a ha e
  obtain ⟨l,p,q⟩ := s x r a ha e
  obtain ⟨m,c,d⟩ := s' x r a ha e
  exact ⟨_,p.add c,by rw [Int.cast_add]; exact add_le_add q d⟩

theorem fixed (b : Bool) (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℤ) :
    Cash b μ (Steps.fixed a) (μ.real univ*a) := by
  refine ⟨fun _ ↦ (a:ℝ),integrable_const _,?_,fun _ j i _ _ ↦ ⟨_,aligned (Word.rep_const a) j,le_rfl⟩⟩
  rw [integral_const,smul_eq_mul]

theorem total {α : Type} {L : List α} {F : α → Steps} {V : α → ℝ}
    (h : ∀ a ∈ L, Cash b μ (F a) (V a)) :
    Cash b μ (Steps.total F L) (L.map V).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    have z := fixed b μ 0
    rw [Int.cast_zero,mul_zero] at z
    exact z
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).join (ih (fun u c ↦ h u (List.mem_cons_of_mem _ c)))

theorem prefixPay (b : Bool) (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) (a : ℤ) :
    Cash b μ (prefixCode k a) (μ.real (prefixSet b k)*a) := by
  let f := (prefixSet b k).indicator (fun _ ↦ (a:ℝ))
  refine ⟨f,(integrable_const _).indicator (prefix_meas b k),?_,?_⟩
  · unfold f
    rw [integral_indicator_const _ (prefix_meas b k),smul_eq_mul]
  intro x j i hi e
  refine ⟨_,aligned (Word.rep_initial ((k+3-i)/4) a) j,?_⟩
  have t : j < (k+3-i)/4 ↔ x ∈ prefixSet b k := by rw [e.cut]; omega
  unfold f
  by_cases z : x ∈ prefixSet b k
  · rw [ite_eq_left (t.mpr z),indicator_of_mem z]
  rw [ite_eq_right (mt t.mp z),indicator_of_notMem z,Int.cast_zero]

theorem intervalPay (b : Bool) (μ : Measure ℝ) [IsFiniteMeasure μ] {l r : ℕ} (h : l ≤ r)
    (a : ℤ) : Cash b μ (interval l r a) (μ.real (strip b l r)*a) := by
  have v := (prefixPay b μ r a).join (prefixPay b μ l (-a))
  apply v.relax
  rw [strip,measureReal_sdiff (μ := μ) (prefix_mono b h) (prefix_meas b l),
    Int.cast_neg]
  exact le_of_eq (by ring)

end Cash
end
end Ruler170.Focus
open Ruler170.Focus
#print axioms Cash.intervalPay
#print axioms Cash.total
