module

public import Ruler170.ExactRight
public import Ruler170.SeriesAlgorithm

/-!
# Rational mass at any fixed rational boundary

The array stores the computed pairs. Its zero element is the zero pair.
The default for an out-of-range lookup plays no role in the recurrence.
The moving boundary uses the same fixed system at every order.
-/

@[expose] public section
open MeasureTheory Set Finset

namespace Ruler170.Exact.Moving
open PolynomialTrial Stationary

def zero : Item := ⟨0,[]⟩

def fetch (a : Array Item) (i : ℕ) : Item := a[i]?.getD zero

def build (s : ℚ) (S : System) (g p : Curve) : ℕ → Array Item
  | 0 => #[zero]
  | n+1 =>
    let a := build s S g p n
    a.push (next s S g p n (fetch a))

def combine (a : Array Item) (n : ℕ) : Item :=
  ⟨∑ i ∈ range (n+1), (fetch a i).x,
    Curve.pack (Curve.many (n+1) fun i ↦ (fetch a i).f)⟩

def pair (s : ℚ) (S : System) (h : Curve) (k : ℕ) : Item :=
  let g := base s h
  let a := build s S g (direction s S h) (k+8)
  let u := combine a (k+8)
  ⟨aRef+u.x,Curve.pack (g ++ u.f)⟩

def inWindow (s : ℚ) : Bool := decide (0.160103 ≤ s ∧ s ≤ 0.160297)

def point (S : System) (h : Curve) (k : ℕ) (s : ℚ) : ℚ :=
  if inWindow s then
    let x := pair s S h k
    x.x + x.f.total s 1
  else 0

theorem window (s : ℚ) : (s:ℝ) ∈ axis ↔ inWindow s = true := by
  rw [axis,Set.mem_Icc,inWindow,decide_eq_true_eq]
  have a : ((0.160103:ℚ):ℝ) = 0.160103 := by norm_num
  have b : ((0.160297:ℚ):ℝ) = 0.160297 := by norm_num
  rw [← a,← b,Rat.cast_le,Rat.cast_le]

theorem zero_val : zero.Matches 0 := by
  refine ⟨Rat.cast_zero,funext (Curve.val_nil ·),fun _ ↦ rfl⟩

theorem size (s : ℚ) (S : System) (g p : Curve) (n : ℕ) :
    (build s S g p n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [build,Array.size_push,ih]

variable {s : ℚ} (hs : (s:ℝ) ∈ axis)
    {h : Curve} {S : System} (ok : S.Correct h)

include hs

theorem solve_off (Y : Series.Pair) (g : ℝ → ℝ)
    {t : ℝ} (ht : t ∉ Icc (s:ℝ) 1) : (Series.solve hs g Y).2 t = 0 := by
  simp only [Series.solve,Cells.invert,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Stationary.cut,
    indicator_of_notMem ht,Cells.off_step _ _ _ ht,sub_zero,smul_eq_mul,mul_zero,add_zero]

theorem off (g : ℝ → ℝ) (k : ℕ) {t : ℝ} (ht : t ∉ Icc (s:ℝ) 1) :
    (Series.approximatePair hs g k).2 t = 0 := by
  have E (i : ℕ) : (Series.terms hs g i).2 t = 0 := by
    cases i with
    | zero => rw [Series.term_zero]; rfl
    | succ i => rw [Series.term_succ,solve_off hs _ _ ht]
  simp only [Series.approximatePair,Series.part,Pi.add_apply,padded,Stationary.cut,
    indicator_of_notMem ht,E,sum_const_zero,add_zero]

include ok

theorem lookup_ok (n : ℕ) :
    ∀ i ≤ n, (fetch (build s S (base s h) (direction s S h) n) i).Matches
      (Series.terms hs h.val i) := by
  induction n with
  | zero =>
    intro i hi
    have e : i = 0 := by omega
    rw [e,Series.term_zero]
    exact zero_val
  | succ n ih =>
    intro i hi
    rw [build]
    rcases lt_or_eq_of_le hi with l|l
    · unfold fetch
      rw [Array.getElem?_push,size,ite_eq_right l.ne]
      exact ih i (by omega)
    subst i
    rw [Series.term_succ]
    unfold fetch
    rw [Array.getElem?_push,size,ite_eq_left rfl,Option.getD_some]
    exact next_val hs ok ih

theorem combined (n : ℕ) :
    let a := build s S (base s h) (direction s S h) n
    ((combine a n).x:ℝ) = (Series.part (Series.terms hs h.val) n).1 ∧
      (combine a n).f.val = (Series.part (Series.terms hs h.val) n).2 := by
  dsimp only [combine,Series.part]
  constructor
  · rw [Rat.cast_sum]
    exact sum_congr rfl fun i hi ↦
      (lookup_ok hs ok n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  funext t
  rw [Curve.val_pack,Curve.val_many]
  exact sum_congr rfl fun i hi ↦ congrFun
    (lookup_ok hs ok n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.1 t

theorem pair_val (k : ℕ) :
    ((pair s S h k).x:ℝ) = (Series.approximatePair hs h.val k).1 ∧
      (pair s S h k).f.val = (Series.approximatePair hs h.val k).2 := by
  obtain ⟨l,r⟩ := combined hs ok (k+8)
  dsimp only [pair,Series.approximatePair]
  constructor
  · rw [Rat.cast_add,cast_a,l]
  funext t
  rw [Curve.val_pack,Curve.val_add,val_base hs,r]
  rfl

omit hs in
theorem point_val (k : ℕ) (s : ℚ) :
    (point S h k s : ℝ) = Series.massAt h.val k s := by
  rw [point,Series.massAt]
  by_cases a : (s:ℝ) ∈ axis
  · rw [ite_eq_left ((window s).mp a),dite_eq_left a]
    obtain ⟨p,q⟩ := pair_val a ok k
    dsimp only [mass]
    rw [Rat.cast_add,p,Curve.total_val _ _ _ (le_one a),q]
    apply congrArg (_ + ·)
    symm
    exact Tape.support_eq (by exact_mod_cast le_one a)
      (by rw [Rat.cast_one]; exact fun _ ht ↦ off a _ _ ht)
  rw [ite_eq_right (mt (window s).mpr a),dite_eq_right a,Rat.cast_zero]

end Ruler170.Exact.Moving

#print axioms Ruler170.Exact.Moving.point_val
