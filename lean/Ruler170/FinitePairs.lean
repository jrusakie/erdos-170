module

public import Ruler170.Regroup
public import Ruler170.QuinticBound
public import Ruler170.Hundred

/-!
# Finite readouts of the integer series

At a fixed, proved precision the input to the selection algorithm can
be a single rational number. An individual large numerator is also
checked directly, without running that algorithm or generating arrays.
-/

@[expose] public section
open SparseRulers.Reference
namespace Ruler170.Regroup
open Stationary

/-- All selected positions up to this depth are the original u. -/
def Readout (a : ℚ) (depth : ℕ) : Prop :=
  ∀ i, let p := state (fun _ => a) i
       p.1 ≤ depth → p.2 = (Arithmetic.u p.1:ℤ)

theorem readout {a : ℚ} {depth : ℕ}
    (h : |(a:ℝ)-rulerConstant| < (1/2:ℝ)^(depth+6)) : Readout a depth := by
  intro i
  dsimp only
  rw [← state_cast,Arithmetic.u_eq]
  cases i with
  | zero => simp [state,Harmonic.head]
  | succ i =>
    let n := (state (fun _ => (a:ℝ)) i).1 + 1
    change (choose n (a:ℝ)).1 ≤ depth →
      (choose n (a:ℝ)).2 = (numerator (choose n (a:ℝ)).1 : ℤ)
    intro e
    have le : n ≤ depth := by have := location n (a:ℝ); omega
    apply recover (h.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.add_le_add_right le 6)))
    simpa only [Int.cast_natCast] using rounded (choose n (a:ℝ)).1

/-- An independent sufficient test for any one proposed integer. -/
theorem individual {j k : ℕ}
    (h : |(k:ℝ)-2^j*rulerConstant| < 3/8) : Arithmetic.u j = k := by
  rw [Arithmetic.u_eq]
  have e := abs_le.mp (rounded j)
  have f := abs_lt.mp h
  have E : (numerator j:ℝ) < k+1 ∧ (k:ℝ) < numerator j+1 :=
    ⟨by linarith only [e,f],by linarith only [e,f]⟩
  have : numerator j < k+1 ∧ k < numerator j+1 := by exact_mod_cast E
  omega

theorem short : Readout shortQ 5 := by
  apply readout
  have U := Erdos170.erdos170.quintic.2.2.2
  rw [Erdos170.erdos170.answer,value_eq] at U
  have L := Harmonic.lower
  apply abs_lt.mpr
  norm_num [shortQ]
  constructor
  · nlinarith only [U]
  · linarith only [L]

/-- The first seven terms can already be read in six blocks.
The only paired term here uses positions two and three. -/
theorem six_blocks :
    Arithmetic.u 4 = 25 ∧ Arithmetic.u 5 = 50 ∧ Arithmetic.u 6 = 100 ∧ Arithmetic.u 7 = 200 ∧
    2*Arithmetic.delta 2 + Arithmetic.delta 3 = 1 ∧
    Arithmetic.delta 4 = 0 ∧ Arithmetic.delta 5 = 0 ∧ Arithmetic.delta 6 = 0 := by
  have U := Erdos170.erdos170.quintic.2.2.2
  rw [Erdos170.erdos170.answer,value_eq] at U
  have L := Harmonic.lower
  have H : rulerConstant < 1.5612 := by nlinarith only [U]
  have E : Arithmetic.u 4 = 25 ∧ Arithmetic.u 5 = 50 ∧ Arithmetic.u 6 = 100 ∧
      Arithmetic.u 7 = 200 := by
    refine ⟨individual ?_,individual ?_,individual ?_,individual ?_⟩ <;>
      apply abs_lt.mpr <;> constructor <;> norm_num <;> linarith only [L,H]
  obtain ⟨u,v,w,z⟩ := E
  refine ⟨u,v,w,z,?_⟩
  have e : Arithmetic.u 2 = 6 := by
    apply individual
    apply abs_lt.mpr
    constructor <;> norm_num <;> linarith only [L,H]
  simp only [Arithmetic.delta,show (2:ℕ)+1 = 3 from rfl,show (3:ℕ)+1 = 4 from rfl,
    show (4:ℕ)+1 = 5 from rfl,show (5:ℕ)+1 = 6 from rfl,show (6:ℕ)+1 = 7 from rfl,e,u,v,w,z]
  generalize Arithmetic.u 3 = k
  omega

theorem mid_precision (h : |rulerConstant-printed| < 3.2e-43) :
    |(midQ:ℝ)-rulerConstant| < (1/2:ℝ)^141 := by
  have e := abs_lt.mp h
  unfold printed at e
  apply abs_lt.mpr
  norm_num [midQ]
  constructor <;> linarith only [e]

theorem middle (h : |rulerConstant-printed| < 3.2e-43) :
    Readout midQ 135 ∧ Arithmetic.u 135 = 67991915388261982330580679735393136622117 := by
  have e := abs_lt.mp h
  unfold printed at e
  refine ⟨readout (mid_precision h),?_⟩
  apply individual
  apply abs_lt.mpr
  norm_num
  constructor <;> linarith only [e]

theorem fine_precision (h : Places rulerConstant) :
    |(fineQ:ℝ)-rulerConstant| < (1/2:ℝ)^333 := by
  obtain ⟨e,f,_⟩ := h
  unfold mass100 at e f
  apply abs_lt.mpr
  rw [show (333:ℕ) = 200+133 from rfl,pow_add]
  norm_num [fineQ]
  constructor <;> linarith only [e,f]

theorem fine (h : Places rulerConstant) :
    Readout fineQ 327 ∧
    Arithmetic.u 327 = 426792170075923653698818836641136994848451629711477249541372188724459890573380764271094044097572329 := by
  refine ⟨readout (fine_precision h),?_⟩
  obtain ⟨e,f,_⟩ := h
  unfold mass100 at e f
  apply individual
  apply abs_lt.mpr
  rw [show (327:ℕ) = 200+127 from rfl,pow_add]
  norm_num
  constructor <;> linarith only [e,f]

end Ruler170.Regroup
#print axioms Ruler170.Regroup.short
#print axioms Ruler170.Regroup.middle
#print axioms Ruler170.Regroup.fine
