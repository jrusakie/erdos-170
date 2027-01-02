module

public import Ruler170.FocusCode
public import Ruler170.GramMask

/-! Lectura sin préstamo de los 1 003 nodos, a partir de TreeTurnPacked
y SplineWord. Se preserva la cota independiente al perder un nodo. -/

@[expose] public section
open Finset Ruler170.Gram.Digits
namespace Ruler170.Focus
namespace Word

private theorem spread_eq (n : ℕ) : spread n = ones radix n := rfl

def Rep (w : Word) (f : ℕ → ℤ) : Prop :=
  w.val = pack radix 1003 f ∧ ∀ j < 1003, |f j| ≤ w.lim

variable {u v : Word} {f g : ℕ → ℤ}

theorem Rep.nonneg (h : u.Rep f) (test : u.accept = true) : ∀ j < 1003, 0 ≤ f j := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  obtain ⟨⟨size,pos⟩,bits⟩ := test
  rw [viewMask,spread_eq,← mask] at bits
  obtain ⟨r,d⟩ := masked_bound (w := 160) (t := 159) (by decide) (by decide) bits
  let x (i : ℕ) : ℤ := Gram.Digits.digit radix u.val.toNat i
  have E : pack radix 1003 x = pack radix 1003 f := by
    rw [show (2:ℕ)^160 = radix from rfl] at r
    unfold x
    rw [← cast_packNat,recover,Nat.mod_eq_of_lt r,Int.toNat_of_nonneg pos,h.1]
  have F : ∀ i < 1003, f i + 0 = x i := by
    apply read_shifted (by decide : (0:ℤ) < (radix:ℤ))
    · intro i hi
      have m := (h.2 i hi).trans_lt size
      rw [add_zero]
      exact (mul_lt_mul_of_pos_left m (by decide : (0:ℤ) < 2)).trans_le (by decide)
    · intro i hi
      have a : x i < (2:ℤ)^159 := by
        unfold x radix
        exact_mod_cast d i hi
      constructor
      · exact Int.natCast_nonneg _
      exact (mul_lt_mul_of_pos_left a (by decide : (0:ℤ) < 2)).trans_le (by decide)
    simpa only [add_zero,E] using (Int.ModEq.refl (n := (radix:ℤ)^1003) (pack radix 1003 x))
  intro i hi
  rw [← add_zero (f i),F i hi]
  exact Int.natCast_nonneg _

theorem rep_const (a : ℤ) : (const a).Rep (fun _ ↦ a) := by
  refine ⟨?_,fun _ _ ↦ le_of_eq (Int.natCast_natAbs a).symm⟩
  simp only [const,spread_eq,ones_eq (by decide : 1 < radix),cast_packNat,pack,Nat.cast_one,one_mul,mul_sum]

theorem rep_below (k : ℕ) : (below k).Rep (fun j ↦ if j < k then 1 else 0) := by
  refine ⟨?_,fun j _ ↦ ?_⟩
  · have eq : (range 1003).filter (fun j ↦ j < k) = range (min 1003 k) := by
      ext i
      simp only [mem_filter,mem_range,lt_min_iff]
    simp only [below,spread_eq,ones_eq (by decide : 1 < radix),cast_packNat,pack,Nat.cast_one,one_mul,
      ite_mul,zero_mul,← sum_filter,eq]
  simp only [below]
  split <;> decide

theorem Rep.add (a : u.Rep f) (b : v.Rep g) : (u.add v).Rep (fun j ↦ f j + g j) := by
  refine ⟨?_,fun j hj ↦ (abs_add_le _ _).trans (add_le_add (a.2 j hj) (b.2 j hj))⟩
  simp only [Word.add,a.1,b.1,pack,add_mul,sum_add_distrib]

theorem Rep.sub (a : u.Rep f) (b : v.Rep g) : (u.sub v).Rep (fun j ↦ f j - g j) := by
  refine ⟨?_,fun j hj ↦ (abs_sub _ _).trans (add_le_add (a.2 j hj) (b.2 j hj))⟩
  simp only [Word.sub,a.1,b.1,pack_sub]

theorem Rep.scale (a : u.Rep f) (z : ℤ) : (scale z u).Rep (fun j ↦ z * f j) := by
  refine ⟨?_,fun j hj ↦ ?_⟩
  · simp only [Word.scale,a.1,pack,mul_assoc,mul_sum]
  simp only [Word.scale,Int.natCast_natAbs,abs_mul]
  exact mul_le_mul_of_nonneg_left (a.2 j hj) (abs_nonneg z)

theorem rep_collect {α : Type} {f : α → Word} {g : α → ℕ → ℤ} {xs : List α}
    (h : ∀ a ∈ xs, (f a).Rep (g a)) :
    (collect f xs).Rep (fun j ↦ (xs.map (fun x ↦ g x j)).sum) := by
  induction xs with
  | nil => simpa only [collect,List.foldr_nil,List.map_nil,List.sum_nil] using rep_const 0
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).add (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))

theorem rep_initial (k : ℕ) (u : ℤ) :
    (scale u (below k)).Rep (fun j ↦ if j < k then u else 0) := by
  simpa only [mul_ite,mul_one,mul_zero] using (rep_below k).scale u

theorem rep_final (k : ℕ) (u : ℤ) :
    ((const u).sub (scale u (below k))).Rep (fun j ↦ if j < k then 0 else u) := by
  simpa only [sub_ite,sub_self,sub_zero] using (rep_const u).sub (rep_initial k u)

variable {w : Word} {x : ℤ}

private theorem floor_half (p : |x| < 2^159) (y : ℤ) :
    (x+(radix:ℤ)*y+2^159)/(radix:ℤ) = y := by
  have a : (radix:ℤ) = 2^159+2^159 := by decide
  obtain ⟨l,r⟩ := abs_lt.mp p
  have b : 0 ≤ x+2^159 := by linarith only [l]
  have c : x+2^159 < (radix:ℤ) := by linarith only [r,a]
  rw [add_right_comm,Int.add_mul_ediv_left _ _ (by decide : (radix:ℤ) ≠ 0),
    Int.ediv_eq_zero_of_lt b c,zero_add]


def dropOne (f : ℕ → ℤ) (i : ℕ) := if i < 1002 then f (i+1) else 0

private theorem pad (n : ℕ) (g : ℕ → ℤ) (e : g n = 0)
    (h : ∀ i < n, g i = f (i+1)) :
    pack radix n (fun i ↦ f (i+1)) = pack radix (n+1) g := by
  unfold pack
  rw [sum_range_succ (n := n) (f := fun i ↦ g i * (radix:ℤ)^i),e,zero_mul,add_zero]
  exact sum_congr rfl fun i hi ↦ by rw [h i (mem_range.mp hi)]

theorem Rep.next (p : w.Rep f) (q : w.good = true) : w.next.Rep (dropOne f) := by
  have a : |f 0| < 2^159 := (p.2 0 (by decide)).trans_lt (of_decide_eq_true q)
  refine ⟨?_,?_⟩
  · simp only [Word.next,p.1]
    rw [show 1003=1002+1 by rfl,pack_succ,floor_half a]
    exact pad (f := f) 1002 (dropOne f) (by simp [dropOne]) (fun i hi ↦ ite_eq_left hi)
  intro i hi
  change |dropOne f i| ≤ w.lim
  by_cases k : i < 1002
  · simpa only [dropOne,ite_eq_left k] using p.2 (i+1) (by omega)
  rw [show dropOne f i = 0 from ite_eq_right k,abs_zero]
  exact (abs_nonneg _).trans (p.2 0 (by decide))

end Word

def Reads (w : Word) (j : ℕ) (x : ℤ) : Prop :=
  ∃ f : ℕ → ℤ, w.Rep f ∧ f j = x

variable {w z : Word} {f : ℕ → ℤ} {j : ℕ} {x y : ℤ}

theorem aligned (p : w.Rep f) (j : ℕ) : Reads w j (f j) := ⟨_,p,rfl⟩

theorem Reads.add (a : Reads w j x) (b : Reads z j y) : Reads (w.add z) j (x+y) := by
  obtain ⟨_,f,rfl⟩ := a
  obtain ⟨_,g,rfl⟩ := b
  exact aligned (f.add g) j

theorem Reads.sub (a : Reads w j x) (b : Reads z j y) : Reads (w.sub z) j (x-y) := by
  obtain ⟨_,f,rfl⟩ := a
  obtain ⟨_,g,rfl⟩ := b
  exact aligned (f.sub g) j

theorem Reads.scale (a : Reads w j x) (k : ℤ) : Reads (Word.scale k w) j (k*x) := by
  obtain ⟨_,f,rfl⟩ := a
  exact aligned (f.scale k) j

theorem Reads.nonneg (a : Reads w j x) {n : ℕ} (h : j < n) (m : n ≤ 1003) (b : w.inside n = true) : 0 ≤ x := by
  obtain ⟨_,f,rfl⟩ := a
  have z := (f.add (Word.rep_final n w.lim)).nonneg b j (by omega)
  rwa [ite_eq_left h,add_zero] at z

end Ruler170.Focus
open Ruler170.Focus
#check @Word.Rep.next
#print axioms Word.Rep.next
#print axioms Reads.nonneg
#print axioms Word.rep_collect
