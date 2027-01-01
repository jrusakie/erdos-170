module

public import Ruler170.SplineAdjusted

/-! Reutilizar desigualdades entre prefijos sin excluir átomos en las costuras. -/

@[expose] public section
open Real Set MeasureTheory
namespace Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Borel CosInt Ruler170.Harmonic.Laplace

open Ruler170.Harmonic Ruler170.Branches Ruler170.Branches.Trees.Even SparseRulers

open Ruler170.Harmonic.Laplace.Extra
namespace Ledger

structure Entry where
  k : ℕ
  l : ℕ
  cap : ℤ
  deriving DecidableEq

structure Loan where
  entry : Entry
  units : ℕ

def Loan.rate (q : Loan) : ℤ := 10000*q.units
def Loan.cost (q : Loan) : ℤ := q.units*q.entry.cap
def Loan.line (q : Loan) := plus (stepCode q.entry.l q.rate) (stepCode q.entry.k (-q.rate))

def pages : List Loan → Panel
  | [] => flatPanel (.const 0)
  | q :: qs => plus q.line (pages qs)

def cost : List Loan → ℤ
  | [] => 0
  | q :: qs => q.cost + cost qs

def accepts (T : List Entry) (L : List Loan) := L.all fun q ↦ decide (q.entry ∈ T)

noncomputable section

def Before (μ : Measure ℝ) (k : ℕ) (v : ℤ) := (v:ℝ) < 100000000*μ.real (Ico 0 (tick k))
def Inside (μ : Measure ℝ) (k l : ℕ) (v : ℤ) :=
  100000000*μ.real (Icc (tick k) (tick l)) < (v:ℝ)

def Entry.Holds (e : Entry) (μ : Measure ℝ) :=
  e.k < 200 ∧ e.l < 200 ∧
    100000000*(μ.real (Ico 0 (tick e.l)) - μ.real (Ico 0 (tick e.k))) ≤ (e.cap:ℝ)

def Book (μ : Measure ℝ) (T : List Entry) := ∀ e ∈ T, e.Holds μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {k l : ℕ} {v : ℤ} {T : List Entry}

omit [IsFiniteMeasure μ] in
theorem Book.cons {e : Entry} (h : e.Holds μ) (b : Book μ T) : Book μ (e::T) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|a
  · exact h
  exact b _ a

omit [IsFiniteMeasure μ] in
theorem Before.entry (h : Before μ k v) (b : k < 200) : Entry.Holds ⟨k,0,-v⟩ μ := by
  refine ⟨b,show 0 < 200 by decide,?_⟩
  change 100000000 * (μ.real (Ico 0 (tick 0)) - μ.real (Ico 0 (tick k))) ≤ ((-v:ℤ):ℝ)
  rw [Int.cast_neg,show tick 0 = 0 by norm_num [tick],Ico_self,measureReal_empty]
  unfold Before at h
  linarith only [h]

theorem Inside.entry (h : Inside μ k l v) (a : k ≤ l) (b : l < 200) :
    Entry.Holds ⟨k,l,v⟩ μ := by
  refine ⟨a.trans_lt b,b,?_⟩
  have p : 0 ≤ tick k := by unfold tick; positivity
  have q : tick k ≤ tick l := div_le_div_of_nonneg_right (by exact_mod_cast a) (by norm_num)
  have dj : Disjoint (Ico 0 (tick k)) (Ico (tick k) (tick l)) :=
    disjoint_left.mpr fun _ x y ↦ x.2.not_ge y.1
  have e := measureReal_union (μ := μ) dj measurableSet_Ico
  rw [Ico_union_Ico_eq_Ico p q] at e
  have z : μ.real (Ico (tick k) (tick l)) ≤ μ.real (Icc (tick k) (tick l)) :=
    measureReal_mono Ico_subset_Icc_self
  unfold Inside at h
  change 100000000*(μ.real (Ico 0 (tick l)) - μ.real (Ico 0 (tick k))) ≤ (v:ℝ)
  linarith only [e,z,h]

def Loan.test (q : Loan) : Test :=
  (q.rate:ℝ) • left (tick q.entry.l) + ((-q.rate:ℤ):ℝ) • left (tick q.entry.k)

theorem Loan.paid {q : Loan} (h : q.entry.Holds μ) :
    Minor q.line q.test.val ∧ 10000 * action μ q.test ≤ (q.cost:ℝ) := by
  refine ⟨(step_minor h.2.1 _).add (step_minor h.1 _),?_⟩
  rw [test,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,left_eval,left_eval,cost,rate]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h.2.2 (Nat.cast_nonneg (α := ℝ) q.units)]

theorem Book.paid (b : Book μ T) {L : List Loan} (h : accepts T L = true) :
    ∃ f : Test, Minor (pages L) f.val ∧ 10000 * action μ f ≤ (cost L:ℝ) := by
  induction L with
  | nil => exact ⟨0,Minor.zero,by simp [cost]⟩
  | cons q qs ih =>
    rw [accepts,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨s,t⟩ := Loan.paid (q := q) (b _ h.1)
    obtain ⟨f,u,v⟩ := ih h.2
    exact ⟨q.test+f,s.add u,by rw [map_add,mul_add,cost,Int.cast_add]; exact add_le_add t v⟩

theorem Book.charge (b : Book μ T) {L : List Loan} (h : accepts T L = true) :
    Twin μ (.line (pages L)) nilTrack ((cost L:ℝ)/10000) := by
  obtain ⟨f,u,v⟩ := b.paid h
  exact Twin.on_left (f := f) (Track.linear u) (by linarith only [v])

def initial : List Entry := [⟨16,0,-55000000⟩,⟨0,20,65500000⟩]

theorem start (hf : Feasible μ) (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    (hL : LeftMass μ) : Book μ initial := by
  have a : Before μ 16 55000000 := by
    rw [Before,show tick 16 = 0.08 by norm_num [tick]]
    norm_num
    linarith only [third_raise hf hc hL]
  have b : Inside μ 0 20 65500000 := by
    rw [Inside,show tick 0 = 0 by norm_num [tick],show tick 20 = 0.1 by norm_num [tick]]
    norm_num
    linarith only [fourth_raise hf hc hL]
  exact Book.cons (a.entry (by decide)) (Book.cons (b.entry (by decide) (by decide))
    (by intro e h; simp at h))

end
end Ledger
end Ruler170.Branches.Trees.Turn.Spline
open Ruler170.Branches.Trees.Turn.Spline.Ledger
#check @Book.charge
#check @start
#print axioms Inside.entry
#print axioms Book.charge
#print axioms start
