module

public import Ruler170.ExactSolve

/-!
# The correction of a given total degree

The scalar multiple of the current coefficient cancels between the two
linear maps. Each ordered pair on the indicated diagonal is included.
-/

@[expose] public section
open MeasureTheory Set Finset

namespace Ruler170.Exact.Moving
open PolynomialTrial Stationary Stationary.Mesh Elimination

def residual (s : ℚ) (g : Curve) : Curve :=
  Curve.pack (Curve.scale aRef g ++ g.cross g ++ [⟨⟨s,true⟩,.scalar (-1)⟩])

def discrepancy (s : ℚ) (S : System) (g : Curve) (x : Item) : Curve :=
  g.cross x.f ++ x.f.cross g ++ Curve.scale (-1) (action s x.f S.M)

def quadratic (x y : Item) : Curve := Curve.scale x.x y.f ++ x.f.cross y.f

def next (s : ℚ) (S : System) (g p : Curve) (n : ℕ) (X : ℕ → Item) : Item :=
  let z := if n = 0 then -g.sample s else 0
  let r := if n = 0 then residual s g else []
  let e := discrepancy s S g (X n)
  let d := Curve.many (n+1) fun i ↦ quadratic (X i) (X (n-i))
  solve s S p z (Curve.scale (-1) (Curve.pack (r ++ e ++ d)))

variable {n : ℕ} {s : ℚ} (hs : (s:ℝ) ∈ axis)
    {h : Curve} {S : System} (ok : S.Correct h)
    {u v : Item} {U V : Series.Pair}

theorem product (a : u.Matches U) (b : v.Matches V) (t : ℝ) :
    (quadratic u v).val t = Series.product U V t := by
  rw [quadratic,Curve.val_add,Curve.val_scale,Curve.val_cross _ _ _ a.2.2,a.1,a.2.1,b.2.1]
  rfl

theorem diagonal {X : ℕ → Item} {Y : ℕ → Series.Pair}
    (m : ∀ i ≤ n, (X i).Matches (Y i)) (t : ℝ) :
    (Curve.many (n+1) fun i ↦ quadratic (X i) (X (n-i))).val t =
      ∑ j ∈ Series.diagonal n, Series.product (Y j.1) (Y j.2) t := by
  rw [Curve.val_many]
  apply Finset.sum_bij (fun i _ ↦ (i,n-i))
  · intro i hi
    have H := mem_range.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨hi,Finset.mem_range.mpr (by omega)⟩,
      Nat.add_sub_of_le (Nat.le_of_lt_succ H)⟩
  · intro i _ j _ e
    exact (Prod.mk.inj e).1
  · rintro ⟨i,j⟩ w
    have H := Series.index w
    simp only at H
    exact ⟨i,mem_range.mpr (by omega),by simp [show n-i=j by omega]⟩
  · intro i hi
    exact product (m i (Nat.le_of_lt_succ (mem_range.mp hi))) (m _ (Nat.sub_le _ _)) t

include hs

theorem residual_val (h : Curve) (t : ℝ) (ht : t ∈ Icc (s:ℝ) 1) :
    (residual s (base s h)).val t = Series.R s h.val t := by
  have H : Poly.val (.scalar (-1)) t = (-1:ℝ) := by
    exact (Poly.scalar_eq t (-1)).trans (by norm_num)
  rw [residual,Curve.val_pack,Curve.val_add,Curve.val_add,Curve.val_scale,
    Curve.val_cross _ _ _ (balanced_base _ _),val_base hs,cast_a,Curve.val_cons,Curve.val_nil]
  simp only [Gate.val,Cut.onR,ite_true,ht.1,H,add_zero,Series.R,phi,corr,sub_eq_add_neg]

include ok

theorem discrepancy_val (a : u.Matches U) (t : ℝ) :
    (discrepancy s S (base s h) u).val t = Series.error hs h.val U t := by
  rw [discrepancy,Curve.val_add,Curve.val_add,Curve.val_scale,action_val hs,
    Curve.val_cross _ _ _ (balanced_base _ _),Curve.val_cross _ _ _ a.2.2,
    val_base hs,a.2.1,ok.samples,Rat.cast_neg,Rat.cast_one,Series.error,linear,Cells.model]
  ring

theorem next_val {X : ℕ → Item} {Y : ℕ → Series.Pair}
    (m : ∀ i ≤ n, (X i).Matches (Y i)) :
    (next s S (base s h) (direction s S h) n X).Matches
      (Series.solve hs h.val (Series.rhs hs h.val n Y)) := by
  apply solve_eq hs ok
  · by_cases e : n = 0 <;> simp [Series.rhs,e,Curve.val_sample,val_base hs]
  intro t ht
  rw [Curve.val_scale,Curve.val_pack,Curve.val_add,Curve.val_add,
    discrepancy_val hs ok (m n le_rfl),diagonal m,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  by_cases e : n = 0
  · simp only [e,ite_true,residual_val hs h t ht,Series.rhs]
  simp only [ite_eq_right e,Curve.val_nil,Series.rhs]

end Ruler170.Exact.Moving

#print axioms Ruler170.Exact.Moving.next_val
