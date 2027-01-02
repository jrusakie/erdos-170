module

public import Ruler170.SplineProduct
public import Ruler170.Pairing

/-!
# The polynomial tests and the functions in the stationary equations

The quintic branch includes both endpoints. In particular a test on the
reference window cannot silently replace the value at 0.8398 by the plateau.
-/

@[expose] public section
open Polynomial MeasureTheory Set
noncomputable section

namespace Ruler170.PolynomialTrial
open Stationary

def refPoly : ℚ[X] :=
  let u := C 3 * X - C (3/2)
  C 1.11 + C 0.928*u - C 0.352*u^2 - C 0.149*u^3 + C 0.05*u^4 + C 0.009*u^5

def refTape : Tape :=
  .add (.gate ⟨0.1602,true⟩ refPoly)
    (.gate ⟨0.8398,false⟩ (C 1.5959 - refPoly))

theorem ref_eval (x : ℝ) : ev x refPoly = quintic (3*x - 3/2) := by
  norm_num [refPoly,quintic]

theorem ref_run (x : ℝ) : refTape.run x = model x := by
  simp only [refTape,Tape.run,Cut.onR,ite_true,Bool.false_eq_true,ite_false,
    map_sub,ev_C,ref_eval,model]
  norm_num
  split_ifs <;> first | ring1 | linarith

namespace Spline

variable {f g : Spline} {s : ℚ}

theorem Valid.piece (hf : f.Valid s) : Piece (s : ℝ) f.F := by
  refine ⟨f.tape.meas,?_,hf.off⟩
  have H (i : Fin f.n) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc (s : ℝ) 1, |ev t (f.j i).p| ≤ K := by
    obtain ⟨K,hK⟩ := (isCompact_Icc (a := (s : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (cont (f.j i).p).continuousOn
    refine ⟨max K 0,le_max_right _ _,fun t ht ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hK t ht).trans (le_max_left _ _)
  choose K hp hK using H
  refine ⟨∑ i, K i,fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (s : ℝ) 1
  · rw [right_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Jump.right,Tape.run]
    split
    · exact hK i t ht
    · rw [abs_zero]
      exact hp i
  · rw [hf.off t ht,abs_zero]
    exact Finset.sum_nonneg fun i _ ↦ hp i

theorem Valid.domain (hf : f.Valid s) (t : ℝ) (ht : t ∉ Icc (s : ℝ) (↑(1:ℚ))) :
    f.tape.run t = 0 := hf.off t (by simpa only [Rat.cast_one] using ht)

theorem Valid.height (hf : f.Valid s) {d : ℚ} (hd : 0 ≤ d)
    (test : f.tape.Small s 1 d) : ∀ t, |f.F t| ≤ (d : ℝ) := by
  intro t
  by_cases ht : t ∈ Icc (s : ℝ) 1
  · exact test.sound _ (by simpa only [Rat.cast_one] using ht)
  · rw [hf.off t ht,abs_zero]
    exact_mod_cast hd

theorem rat (f : Spline) (x : ℚ) : f.F x = f.tape.atQ x := f.tape.rat x

theorem Valid.correlation (hf : f.Valid s) (g : Spline) (t : ℝ) :
    (f.cross g).run t = corr f.F g.F t := hf.sum.pair g t

theorem Valid.auto (hf : f.Valid s) (t : ℝ) :
    (f.cross f).run t = phi f.F t := hf.sum.pair f t

theorem Valid.both (hf : f.Valid s) (g : Spline) (t : ℝ) :
    (f.two g).run t = symm f.F g.F t := hf.sum.adjoint g t

def first (u : ℚ) (f : Spline) := ((f.tape.scale u).add (f.cross f)).sub (.num 1)

def dual (u : ℚ) (f g : Spline) := ((g.tape.scale u).add (g.two f)).sub (.num 1)

theorem Valid.first_eq (hf : f.Valid s) (u : ℚ) (t : ℝ) :
    (f.first u).run t = (u : ℝ)*f.F t + phi f.F t - 1 := by
  rw [first,Tape.run_sub,Tape.run,Tape.run_scale,hf.auto,Tape.run_num,Rat.cast_one]
  rfl

theorem Valid.dual_eq (hg : g.Valid s) (u : ℚ) (f : Spline) (t : ℝ) :
    (f.dual u g).run t = adj u f.F g.F t - 1 := by
  rw [dual,Tape.run_sub,Tape.run,Tape.run_scale,hg.both,Tape.run_num,Rat.cast_one]
  rfl

theorem reference {d : ℚ} (H : (f.tape.sub refTape).Small 0 1 d) :
    ∀ x ∈ Icc (0 : ℝ) 1, |f.F x - model x| ≤ (d : ℝ) := by
  intro x hx
  have A := H.sound x (by simpa only [Rat.cast_zero,Rat.cast_one] using hx)
  rw [Tape.run_sub,ref_run] at A
  exact A

theorem Valid.integral (hf : f.Valid s) {m : ℚ}
    (h : f.tape.Integral s 1 m) : (∫ x, f.F x) = m := h.sound hf.domain

theorem Valid.weighted (hf : f.Valid s) (p : Tape) {m : ℚ}
    (h : (f.tape.mul p).Integral s 1 m) : (∫ x, f.F x * p.run x) = m := by
  exact h.sound fun t ht ↦ by rw [Tape.run,hf.domain t ht,zero_mul]

end Spline
end Ruler170.PolynomialTrial

#print axioms Ruler170.PolynomialTrial.Spline.Valid.piece
#print axioms Ruler170.PolynomialTrial.Spline.reference
#print axioms Ruler170.PolynomialTrial.Spline.Valid.dual_eq
