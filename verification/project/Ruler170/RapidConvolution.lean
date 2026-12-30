module

public import Ruler170.RapidBasis

/-! Convolución de escalones polinómicos. Los nudos pueden ser negativos. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Rapid
open Ruler170.Enclose Ruler170.Jets

noncomputable def lines (u : Sheet) (x : ℝ) : ℝ := (u.map (fun j ↦ ray j x)).sum
noncomputable def beams (u : Sheet) (x : ℝ) : ℝ := (u.map (fun j ↦ beam j x)).sum

def multiply (u v : Knot) : Knot := (u.1+v.1,times u.2 v.2)

def pairs (u v : Sheet) : Sheet := u.flatMap fun p ↦ v.map (multiply p)

theorem lines_nil (x : ℝ) : lines [] x = 0 := rfl
theorem lines_cons (j : Knot) (u : Sheet) (x : ℝ) :
    lines (j::u) x = ray j x + lines u x := by simp [lines]
theorem lines_append (u v : Sheet) (x : ℝ) :
    lines (u++v) x = lines u x + lines v x := by simp [lines]

theorem beams_nil (x : ℝ) : beams [] x = 0 := rfl
theorem beams_cons (j : Knot) (u : Sheet) (x : ℝ) :
    beams (j::u) x = beam j x + beams u x := by simp [beams]
theorem beams_append (u v : Sheet) (x : ℝ) :
    beams (u++v) x = beams u x + beams v x := by simp [beams]

theorem beams_lift (u : Sheet) (x : ℝ) : beams (u.map liftKnot) x = lines u x := by
  induction u with
  | nil => rfl
  | cons j u ih => rw [List.map_cons,beams_cons,lifted,ih,lines_cons]

theorem beam_product (u v : Knot) (t : ℝ) :
    Integrable (fun x ↦ beam u x * beam v (t-x)) ∧
    (∫ x, beam u x * beam v (t-x)) = beam (multiply u v) t := by
  have P : (fun x ↦ beam u x * beam v (t-x)) =
      (Icc (u.1:ℝ) (t-v.1)).indicator
        (fun x ↦ E u.2 (x-u.1) * E v.2 (t-x-v.1)) := by
    funext x
    by_cases a : (u.1:ℝ) ≤ x
    · rw [beam,ite_eq_left a]
      by_cases b : (v.1:ℝ) ≤ t-x
      · rw [beam,ite_eq_left b,indicator_of_mem
          (show x ∈ Icc (u.1:ℝ) (t-v.1) from ⟨a,by linarith⟩)]
      rw [beam,ite_eq_right b,mul_zero,indicator_of_notMem
        (show x ∉ Icc (u.1:ℝ) (t-v.1) from fun k ↦ b (by linarith only [k.2]))]
    rw [beam,ite_eq_right a,zero_mul,indicator_of_notMem
      (show x ∉ Icc (u.1:ℝ) (t-v.1) from fun h ↦ a h.1)]
  rw [P]
  constructor
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact (((E_cont _).comp (continuous_id.sub continuous_const)).mul
      ((E_cont _).comp ((continuous_const.sub continuous_id).sub continuous_const))).integrableOn_Icc
  rw [integral_indicator measurableSet_Icc,beam,multiply]
  simp only [Int.cast_add]
  split
  · next a =>
    have l : (u.1:ℝ) ≤ t-v.1 := by linarith
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le l]
    have F (x : ℝ) : E u.2 (x-u.1) * E v.2 (t-x-v.1) =
        (fun y ↦ E u.2 y * E v.2 (t-(u.1+v.1:ℝ)-y)) (x-u.1) := by
      rw [show t-x-v.1 = t-(u.1+v.1:ℝ)-(x-u.1) by ring]
    simp_rw [F]
    rw [intervalIntegral.integral_comp_sub_right
      (fun y ↦ E u.2 y * E v.2 (t-(u.1+v.1:ℝ)-y)) (u.1:ℝ),sub_self,
      show t-v.1-u.1 = t-(u.1+v.1:ℝ) by ring,product]
  · next a =>
    rw [Icc_eq_empty_of_lt (by linarith : t-v.1 < (u.1:ℝ)),setIntegral_empty]

theorem one_beam (p : Knot) (v : Sheet) (t : ℝ) :
    Integrable (fun x ↦ beam p x * beams v (t-x)) ∧
    (∫ x, beam p x * beams v (t-x)) = beams (v.map (multiply p)) t := by
  induction v with
  | nil => simp [beams_nil]
  | cons j v ih =>
    simp only [beams_cons,mul_add,List.map_cons]
    obtain ⟨hi,h⟩ := beam_product p j t
    exact ⟨hi.add ih.1,by rw [integral_add hi ih.1,h,ih.2]⟩

theorem all_beams (u v : Sheet) (t : ℝ) :
    Integrable (fun x ↦ beams u x * beams v (t-x)) ∧
    (∫ x, beams u x * beams v (t-x)) = beams (pairs u v) t := by
  induction u with
  | nil => simp [pairs,beams_nil]
  | cons p u ih =>
    simp only [beams_cons,add_mul,pairs,List.flatMap_cons,beams_append]
    obtain ⟨hi,h⟩ := one_beam p v t
    exact ⟨hi.add ih.1,by rw [integral_add hi ih.1,h,ih.2]; rfl⟩

end Ruler170.Rapid
#print axioms Ruler170.Rapid.beam_product
#print axioms Ruler170.Rapid.all_beams
