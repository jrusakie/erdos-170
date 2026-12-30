module

public import Ruler170.EncloseNorm

/-!
# Verified absolute integral of the slope
-/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.Enclose
open Ruler170.Exact Ruler170.Exact.Short Ruler170.PolynomialTrial Ruler170.Stationary

noncomputable def partialRow (f : Data) (t : List Panel) (x : ℝ) :=
  Curve.val (t.flatMap Panel.poly) x / f.scale

theorem total_size (f : Data) (t : List Panel) (a : f.valid = true)
    (h : t.all Panel.valid = true) (b : t.all (good f) = true) :
    Integrable (partialRow f t) ∧ size (partialRow f t) ≤ ((t.map (bill f)).sum:ℚ) := by
  induction t with
  | nil =>
    have E : partialRow f [] = 0 := by
      funext x
      simp only [partialRow,List.flatMap_nil,Curve.val_nil,zero_div,Pi.zero_apply]
    simp [E,size]
  | cons u us ih =>
    rw [List.all_cons,Bool.and_eq_true] at h b
    obtain ⟨i,H⟩ := ih h.2 b.2
    have I := (piece_area h.1 f).1
    have U : partialRow f (u::us) = piece f u + partialRow f us := by
      funext x
      rw [Pi.add_apply,partialRow,List.flatMap_cons,Curve.val_add,add_div]
      rfl
    rw [U,List.map_cons,List.sum_cons,Rat.cast_add]
    refine ⟨I.add i,le_trans ?_ (add_le_add (approved a h.1 b.1) H)⟩
    unfold size
    rw [← integral_add I.abs i.abs]
    exact integral_mono (I.add i).abs (I.abs.add i.abs) (fun x ↦ abs_add_le _ _)

theorem p_budget : size slope.val ≤ 2.43 := by
  have E : slope.val = partialRow slope slope.rows := by
    funext x
    rw [Data.val,Chain.packed]
    rfl
  have T : slope.rows.all (good slope) = true := by decide +kernel
  have G : (slope.rows.map (bill slope)).sum ≤ 2.43 := by decide +kernel
  rw [E]
  apply (total_size slope _ slope_ok (Chain.sizes (Data.ok slope_ok)) T).2.trans
  simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K := ℝ)).mpr G

end Ruler170.Enclose
#print axioms Ruler170.Enclose.p_budget
