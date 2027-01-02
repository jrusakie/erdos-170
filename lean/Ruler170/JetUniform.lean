module

public import Ruler170.JetConvention

/-!
# Uniform source estimates without smoothing at any endpoint
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

open Ruler170.Exact

theorem single_bound {f : Data} {u : Panel} (v : f.valid = true)
    (a : u.valid = true) (b : u.r ≤ B) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : hit r last u x ↔ point r x ∈ domain u) :
    |read (segment f r last u) x - S*(u.poly.val (point r x)/f.scale)| ≤ 2e17 := by
  have E := segment_bound v a b r last p e
  rw [single u _ a]
  by_cases L : point r x ∈ domain u
  · rw [indicator_of_mem L] at E ⊢
    exact E
  rw [indicator_of_notMem L] at E ⊢
  rwa [zero_div,mul_zero]

theorem unrolled {f : Data} (v : f.valid = true) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : ∀ u ∈ f.rows, hit r last u x ↔ point r x ∈ domain u)
    (l : List Panel) (m : ∀ u ∈ l, u ∈ f.rows) :
    |read (l.flatMap (segment f r last)) x - S*(Curve.val (l.flatMap Panel.poly) (point r x) /
      f.scale)| ≤ l.length * (2e17:ℝ) := by
  induction l with
  | nil => simp [read_nil,Curve.val_nil]
  | cons u l ih =>
    have i := m u List.mem_cons_self
    have H := Chain.inside (Data.ok v) i
    have E := single_bound v H.2.1 H.2.2 r last p (e u i)
    have G := ih (fun z hz ↦ m z (List.mem_cons_of_mem u hz))
    rw [List.flatMap_cons,List.flatMap_cons,read_add,Curve.val_add,add_div,mul_add,
      add_sub_add_comm,List.length_cons,Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add E G).trans (by linarith))

theorem S_pos : (0:ℝ) < S := by norm_num [S]

def profile (f : Data) (r last : Bool) (x : ℝ) := read (source f r last) x / S

structure Good (f : Data) : Prop where
  valid : f.valid = true
  small : f.rows.length ≤ 13
  bounded : ∀ x, |f.val x| ≤ 6

theorem uniform {f : Data} (v : Good f) (r last : Bool) {x : ℝ} (p : x ≤ 2)
    (e : ∀ u ∈ f.rows, hit r last u x ↔ point r x ∈ domain u) :
    |profile f r last x - f.val (point r x)| ≤ 1e-70 := by
  have H := unrolled v.valid r last p e f.rows (fun _ i ↦ i)
  have L : (f.rows.length:ℝ) ≤ 13 := by exact_mod_cast v.small
  rw [profile,source,read_gather,raw,Data.val,Chain.packed,div_sub' S_pos.ne',
    abs_div,abs_of_pos S_pos,div_le_iff₀ S_pos]
  norm_num [S] at H ⊢
  linarith only [H,L]

end

end Ruler170.Jets
#print axioms Ruler170.Jets.uniform
