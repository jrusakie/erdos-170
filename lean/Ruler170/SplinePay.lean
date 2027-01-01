module

public import Ruler170.SplineDamp

/-! Minorantes cúbicos de una oferta lineal en las dos medidas. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

def nilTrack : Track := .line (flatPanel (.const 0))
def amount (v : ℤ) : Track := .line (flatPanel (.const v))

def primary (m : Mode) := planarCode library.read m.s.k (-m.x) (-m.y)
def secondary (m : Mode) := axisCode library.read m.s.k (-m.c)

def first : List Mode → Track
  | [] => nilTrack
  | m::ms => (primary m).add (first ms)
def second : List Mode → Track
  | [] => nilTrack
  | m::ms => (secondary m).add (second ms)

def front (L : Leaf) : Track :=
  ((amount (-((S:ℤ)*L.l+chargeCost L.m))).add (first L.modes)).add (.line (portCode L.gates))

def back (L : Leaf) : Track :=
  (amount ((S:ℤ)*((L.m:ℤ)-L.r))).add (second L.modes)

def issue (L : Leaf) (P : List Slice) (k : ℤ) (A B : Track) (n : ℕ) :=
  L.credit P k && ((front L).add A).check n && ((back L).add B).check n

noncomputable section

theorem nil_under : nilTrack.Under (fun _ ↦ 0) := Track.linear Minor.zero

theorem amount_under {v : ℤ} {c : ℝ} (h : (v:ℝ) = (S:ℝ)*c) :
    (amount v).Under (fun _ ↦ c) := by
  apply Track.linear
  exact Minor.of_steps (l := fun _ _ ↦ v) (fun _ ↦ Word.rep_const _)
    (fun _ _ _ _ ↦ h.le)

variable {P : List Slice} {M : List Mode} {L : Leaf} {k : ℤ}

theorem sums (e : M.all (Mode.check P) = true) :
    (first M).Under (fun x ↦ -pulse M x) ∧ (second M).Under (fun x ↦ -echo M x) := by
  induction M with
  | nil => simpa [first,second,pulse,echo] using And.intro nil_under nil_under
  | cons m ms ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    have d := e.1
    simp only [Mode.check,Mode.allowed,Bool.and_eq_true,decide_eq_true_eq] at d
    obtain ⟨a,b⟩ := modes shared d.1.1.1.2.1 m rfl
    obtain ⟨i,j⟩ := ih e.2
    simpa only [first,second,primary,secondary,pulse,echo,List.map_cons,List.sum_cons,neg_add]
      using And.intro (a.add i) (b.add j)

theorem base_under (e : L.credit P k = true) :
    (front L).Under (fun x ↦ -(L.l:ℝ)-L.f x) ∧
    (back L).Under (fun x ↦ -(L.r:ℝ)-L.g x) := by
  rw [Leaf.credit,Bool.and_eq_true,Bool.and_eq_true] at e
  obtain ⟨i,j⟩ := sums e.1.1
  constructor
  · have v : (↑(-((S:ℤ)*L.l+chargeCost L.m)):ℝ) = (S:ℝ)*(-(L.l:ℝ)-charge L.m) := by
      rw [Int.cast_neg,Int.cast_add,Int.cast_mul,Int.cast_natCast,charge_cost]
      ring
    apply (((amount_under v).add i).add (Track.linear (ports_minor L.gates))).weaken
    intro x _
    unfold Leaf.f
    exact le_of_eq (by ring)
  have v : (↑((S:ℤ)*((L.m:ℤ)-L.r)):ℝ) = (S:ℝ)*((L.m:ℝ)-L.r) := by push_cast; rfl
  apply ((amount_under v).add j).weaken
  intro x _
  unfold Leaf.g
  exact le_of_eq (by ring)

variable {A B : Track} {F G : Test} {n : ℕ} {Γ : Context}

theorem issued (h : ∀ d ∈ P, d.atom ∈ Γ ∧ d.belt ∈ Γ)
    (e : issue L P k A B n = true) (d : A.Under F.val) (w : B.Under G.val) :
    Linear chart Γ F G (k:ℝ) := by
  rw [issue,Bool.and_eq_true,Bool.and_eq_true] at e
  obtain ⟨a₀,h₀,h₁,h₂⟩ := Leaf.credit_offer supplied h e.1.1 (Rows.empty chart Γ)
  obtain ⟨l,r,o⟩ := Leaf.credit_bound e.1.1
  rw [Rows.empty_rhs,add_zero] at h₀
  obtain ⟨p,q⟩ := base_under e.1.1
  have i := (p.add d).nonneg e.1.2
  have j := (q.add w).nonneg e.2
  apply Linear.of_bounds a₀ l r (by linarith only [h₀,o])
  · intro x hx
    rw [h₁,Rows.empty_left]
    linarith only [i x hx]
  intro x hx
  rw [h₂,Rows.empty_right]
  linarith only [j x hx]

end
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline
#check @issued
#print axioms sums
#print axioms issued
