module

public import Ruler170.JointEnergy

/-! Energía y variación de las cuatro funciones a trozos, con la convención original en los nudos. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

def Table.charge (T : Table) (o : ℕ) :=
  (((nodes 0 T.rows).map (toll o)).sum:ℝ) / T.den

structure Table.Checked (T : Table) (c j k : ℝ) (o : ℕ) (u : ℝ) : Prop where
  ok : chain knot T.rows = true
  pos : (0:ℝ) < T.den
  energy : ∀ x ∈ Icc b₀ 1, 4*(c+T.val x)^2 + T.der x^2 ≤ j ∧ T.der x^2 ≤ k
  cost : T.charge o ≤ u

theorem sound {T : Table} {m n j k price : ℤ} {o : ℕ} (a : test T m n j k o price = true) :
    T.Checked (m/n) j k o (price/1000) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨c,hd,hn⟩,h⟩,e⟩ := a
  have P : (0:ℝ) < T.den := by exact_mod_cast hd
  refine ⟨c,P,fun x H ↦ ?_,?_⟩
  · rw [← knot_eq] at H
    obtain ⟨p,hp,tp⟩ := Chain.covers c (by decide +kernel : knot < B) H
    rw [Table.val,Table.der,on_panel _ c hp tp,on_panel _ c hp tp]
    exact inspect_pair (Chain.inside c hp).2.1 P (by exact_mod_cast hn)
      (List.all_eq_true.mp h p hp) (Chain.contains tp)
  rw [Table.charge,div_le_div_iff₀ P (by norm_num),mul_comm _ (1000:ℝ)]
  exact_mod_cast e

def base := 1/centre/0.11

theorem top_phi : (phi 71).Checked base 740 740 B 1.854 := by
  have e := sound lag_top
  rw [offset_eq] at e
  unfold base
  convert e using 1; norm_num

theorem bottom_phi : (phi (-48)).Checked base 945 945 B 1.216 := by
  have e := sound lag_bottom
  rw [offset_eq] at e
  unfold base
  convert e using 1; norm_num

theorem top_eta : (eta 71).Checked 0 16 12 knot 1.580 := by
  convert sound line_top using 1 <;> norm_num

theorem bottom_eta : (eta (-48)).Checked 0 19 14 knot 1.610 := by
  convert sound line_bottom using 1 <;> norm_num

variable {T : Table} {c j k u x : ℝ} {o : ℕ}

theorem Table.off (h : chain knot T.rows = true) (t : x ∉ Icc b₀ 1) :
    T.val x = 0 ∧ T.der x = 0 :=
  ⟨pieces_off _ h (by rwa [knot_eq]),pieces_off _ h (by rwa [knot_eq])⟩

theorem measurable_pieces (F : Panel → ℝ → ℝ) (h : ∀ p, Continuous (F p)) (us : List Panel) :
    Measurable (pieces F us) := by
  induction us with
  | nil => exact measurable_const
  | cons u us ih =>
    have eq : pieces F (u::us) = (domain u).indicator (F u) + pieces F us :=
      funext (pieces_cons F u us)
    rw [eq]
    exact ((h u).measurable.indicator (by
      unfold domain hull
      split
      · exact measurableSet_Icc
      exact measurableSet_Ico)).add ih

theorem Table.meas (T : Table) : Measurable T.val := measurable_pieces _ (poly_cont _) _
theorem Table.der_meas (T : Table) : Measurable T.der := measurable_pieces _ (rise_cont _) _

theorem Table.Checked.good (a : T.Checked c j k o u) : Borel.Good T.val ∧ Borel.Good T.der := by
  have H (t : ℝ) : |T.val t| ≤ √|j| + |c| ∧ |T.der t| ≤ √|k| := by
    by_cases h : t ∈ Icc b₀ 1
    · obtain ⟨v,w⟩ := a.energy t h
      have l : |c+T.val t| ≤ √|j| := by
        apply le_of_sq_le_sq _ (sqrt_nonneg _)
        rw [sq_abs,sq_sqrt (abs_nonneg _)]
        linarith only [v,sq_nonneg (T.der t),sq_nonneg (c+T.val t),le_abs_self j]
      constructor
      · simpa only [add_sub_cancel_left] using (abs_sub (c+T.val t) c).trans (add_le_add_left l _)
      apply le_of_sq_le_sq _ (sqrt_nonneg _)
      rw [sq_abs,sq_sqrt (abs_nonneg _)]
      exact w.trans (le_abs_self _)
    rw [(Table.off a.ok h).1,(Table.off a.ok h).2,abs_zero]
    exact ⟨by positivity,by positivity⟩
  exact ⟨⟨T.meas,_,fun t ↦ (H t).1⟩,⟨T.der_meas,_,fun t ↦ (H t).2⟩⟩

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @top_phi
#check @bottom_phi
#check @top_eta
#check @bottom_eta
#check @Table.Checked.good
#print axioms top_phi
#print axioms bottom_phi
#print axioms top_eta
#print axioms bottom_eta
#print axioms Table.Checked.good
