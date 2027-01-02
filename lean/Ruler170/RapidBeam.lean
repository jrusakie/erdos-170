module

public import Ruler170.RapidBudget

/-! El mismo tren cuantizado de los residuos se usa para la masa.
La cota fina se aplica también tras el fin de cada panel, donde
persisten los dos polinomios con signos opuestos. -/

@[expose] public section
open Real MeasureTheory Set Filter
namespace Ruler170.Jets.Sharp
open Ruler170.Enclose Ruler170.Exact Ruler170.Exact.Short Ruler170.Stationary

noncomputable section

theorem tip {f : Data} {u : Panel} (v : f.valid = true)
    (a : u.valid = true) (b : u.r ≤ B) (r front : Bool) {x : ℝ} (p : x ≤ 2)
    (e : edge (index r front u) ≤ x) :
    |atom (pulse f u r front) x - target f u r x| ≤ 9 := by
  have P : |x - edge (index r front u)| ≤ 2 :=
    abs_le.mpr ⟨by linarith only [e],by linarith only [p,edge_pos (index r front u)]⟩
  have H := quant_fine (speed r) _ (length_pos a) (translate (offset r front) (scaled u.z))
    0 S _ (Data.denom_pos v) P
  rw [translate_ok,← index_arg a b] at H
  rw [atom,pulse]
  simp only [ite_eq_left e,terms,E_eq]
  have F : target f u r x = (S:ℝ)/f.denom * eval (scaled u.z) (arg u (point r x)) := by
    rw [target,height,Data.denom,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [F]
  exact H

theorem panel {f : Data} {u : Panel} (v : f.valid = true)
    (a : u.valid = true) (b : u.r ≤ B) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : hit r last u x ↔ point r x ∈ domain u) :
    |read (segment f r last u) x - (domain u).indicator
      (fun z ↦ (S:ℝ)*(height u z / f.scale)) (point r x)| ≤ 18 := by
  rw [segment_eq]
  have J := index_le u a r
  rcases lt_or_ge x (edge (index r true u)) with L|L
  · have E : point r x ∉ domain u := fun h ↦ L.not_ge (e.mpr h).1
    rw [indicator_of_notMem E,atom_zero L,atom_zero (L.trans_le J)]
    split <;> norm_num
  have A := tip v a b r true p L
  by_cases t : last = true ∧ u.r = B
  · rw [ite_eq_left t,sub_zero,indicator_of_mem (e.mp ⟨L,Or.inl t⟩)]
    exact A.trans (by norm_num)
  rw [ite_eq_right t]
  rcases lt_or_ge x (edge (index r false u)) with R|R
  · rw [atom_zero R,sub_zero,indicator_of_mem (e.mp ⟨L,Or.inr R⟩)]
    exact A.trans (by norm_num)
  have E : point r x ∉ domain u := fun h ↦ R.not_gt ((e.mpr h).2.resolve_left t)
  rw [indicator_of_notMem E,sub_zero]
  have C := tip v a b r false p R
  exact (abs_sub_le _ (target f u r x) _).trans (by
    rw [abs_sub_comm (target f u r x)]
    exact (add_le_add A C).trans (by norm_num))

theorem single_cost {f : Data} {u : Panel} (v : f.valid = true)
    (a : u.valid = true) (b : u.r ≤ B) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : hit r last u x ↔ point r x ∈ domain u) :
    |read (segment f r last u) x - S*(u.poly.val (point r x)/f.scale)| ≤ 18 := by
  have E := panel v a b r last p e
  rw [single u _ a]
  by_cases L : point r x ∈ domain u
  · rw [indicator_of_mem L] at E ⊢
    exact E
  rw [indicator_of_notMem L] at E ⊢
  rwa [zero_div,mul_zero]

theorem combined {f : Data} (v : f.valid = true) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : ∀ u ∈ f.rows, hit r last u x ↔ point r x ∈ domain u)
    (l : List Panel) (m : ∀ u ∈ l, u ∈ f.rows) :
    |read (l.flatMap (segment f r last)) x - S*(Curve.val (l.flatMap Panel.poly) (point r x) /
      f.scale)| ≤ l.length * (18:ℝ) := by
  induction l with
  | nil => simp [read_nil,Curve.val_nil]
  | cons u l ih =>
    have i := m u List.mem_cons_self
    have H := Chain.inside (Data.ok v) i
    have E := single_cost v H.2.1 H.2.2 r last p (e u i)
    have G := ih (fun z hz ↦ m z (List.mem_cons_of_mem u hz))
    rw [List.flatMap_cons,List.flatMap_cons,read_add,Curve.val_add,add_div,mul_add,
      add_sub_add_comm,List.length_cons,Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add E G).trans (by linarith))

theorem front_cost {f : Data} (v : Good f) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : ∀ u ∈ f.rows, hit r last u x ↔ point r x ∈ domain u) :
    |profile f r last x - f.val (point r x)| ≤ 3e-88 := by
  have H := combined v.valid r last p e f.rows (fun _ i ↦ i)
  have L : (f.rows.length:ℝ) ≤ 13 := by exact_mod_cast v.small
  rw [profile,source,read_gather,raw,Data.val,Chain.packed,div_sub' S_pos.ne',
    abs_div,abs_of_pos S_pos,div_le_iff₀ S_pos]
  norm_num [S] at H ⊢
  linarith only [H,L]

theorem tight {f : Data} (v : Good f) (r : Bool) :
    Near (source f r false) S (fun x ↦ f.val (point r x)) 6 3e-88 := by
  refine ⟨?_,?_,fun x _ ↦ v.bounded _,by norm_num,?_⟩
  · apply f.meas.comp
    cases r
    · exact measurable_id
    · exact measurable_const.sub measurable_id
  · intro x l
    apply Data.off v.valid
    cases r
    · exact fun h ↦ not_le.mpr (l.trans (show 0 < Ruler170.Stationary.b₀ by norm_num [Ruler170.Stationary.b₀])) h.1
    exact fun h ↦ not_le.mpr (show 1 < 1-x by linarith) h.2
  filter_upwards [ae_regular r] with x p
  intro t
  exact front_cost v r false t (fun u i ↦
    let a := Chain.inside (Data.ok v.valid) i
    grid_free a.2.1 a.2.2 r p)

end
end Ruler170.Jets.Sharp
#print axioms Ruler170.Jets.Sharp.tight
