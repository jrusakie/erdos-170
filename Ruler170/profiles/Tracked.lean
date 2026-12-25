module

public import SparseRulers.CarryDigits
public import SparseRulers.Cylinder

/-!
# Recording the original coarse position of every retained mark

We need a lower bound for all nonnegative step weights, together with the
usual upper bound for total mass. The block size is allowed to grow.
-/
@[expose] public section
open Finset
namespace SparseRulers

theorem CarryDigits.large {v : ℕ} (P : CarryDigits v) :
    Real.sqrt v ≤ P.points.card := by
  classical
  have one (i : Fin v) : ∃ p : P.points × P.points, ∃ c : ℕ, c ≤ 1 ∧
      (p.1.val:ℤ)-p.2.val = i.val-(v:ℤ)*c := by
    obtain ⟨c,hc,x,hx,y,hy,he⟩ := P.total i i.isLt 0 (by decide)
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),c,hc,by simpa using he⟩
  choose f hf using one
  have hinj : Function.Injective f := by
    intro i j h
    obtain ⟨a,ha,ha'⟩ := hf i
    obtain ⟨b,hb,hb'⟩ := hf j
    rw [h] at ha'
    apply Fin.ext
    interval_cases a <;> interval_cases b <;> simp only [Nat.cast_zero, Nat.cast_one,
      mul_zero,mul_one] at ha' hb' <;> omega
  have h := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at h
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨by positivity,by exact_mod_cast h⟩

namespace Cylinder

/-- Each coarse vertex has at least its original normalized mass inside
its own block. The test function may be chosen after the construction. -/
def Tracked {G : Type} [AddCommGroup G] [Fintype G]
    (C : Cylinder G) (n q : ℕ) (B : Finset ℕ) : Prop :=
  ∃ l : ℕ, 0 < l ∧ C.length = n*l ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) →
      (∑ i ∈ B, f i) / Real.sqrt ((n:ℝ)*q) ≤
      (∑ x ∈ C.marks, f (x.1.toNat / l)) /
        Real.sqrt ((C.length:ℝ)*Fintype.card G)

/-- Scalar analogue for a ruler of L *sites*, hence span L-1. -/
def Retains (L : ℕ) (A : Finset ℕ) (n q : ℕ) (B : Finset ℕ) : Prop :=
  ∃ l : ℕ, 0 < l ∧ L = n*l ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) →
      (∑ i ∈ B, f i) / Real.sqrt ((n:ℝ)*q) ≤
      (∑ x ∈ A, f (x / l)) / Real.sqrt L

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  {n q v l h : ℕ} {B : Finset ℕ}

theorem Tracked.relabel {C : Cylinder G} (hC : C.Tracked n q B) (e : G ≃+ H) :
    (C.relabel e).Tracked n q B := by
  obtain ⟨l,hl,he,hf⟩ := hC
  refine ⟨l,hl,he,fun f hp ↦ ?_⟩
  simp only [Cylinder.relabel,sum_map,← Fintype.card_congr e.toEquiv]
  exact hf f hp

theorem recover_anchor {a b d : ℕ} (h : b < d) :
    (a*d+b)/d = a := by
  rw [mul_comm a d, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt h, add_zero]

theorem same_anchor {a b a' b' d : ℕ} (hb : b < d) (hb' : b' < d)
    (he : a*d+b = a'*d+b') : a = a' ∧ b = b' := by
  have h := congrArg (· / d) he
  rw [recover_anchor hb,recover_anchor hb'] at h
  subst a'
  exact ⟨rfl,Nat.add_left_cancel he⟩

theorem replicate {x y : ℝ} (P : CarryDigits v) (hv : 0 < v) (hx : 0 ≤ x)
    (hy : 0 < y) :
    x/Real.sqrt y ≤ (x*P.points.card) / Real.sqrt (y*v) := by
  rw [Real.sqrt_mul hy.le,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_left P.large hx
  nlinarith only [mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg y)]

/-- Ordinary height after expanding by a digit and releasing the last label. -/
def spread [NeZero h] (v : ℕ) (z : (ℤ × G × ZMod h) × ℕ) : ℤ × G :=
  ((z.1.1*(v:ℤ)+z.2)*h+z.1.2.2.val,z.1.2.1)

omit [AddCommGroup G] [Fintype G] in
theorem spread_height [NeZero h] (v : ℕ) (x : ℤ × G × ZMod h) (u : ℕ)
    (hx : 0 ≤ x.1) :
    (spread v (x,u)).1.toNat = (x.1.toNat*v+u)*h+x.2.2.val := by
  have he : (((x.1.toNat*v+u)*h+x.2.2.val:ℕ) : ℤ) = (spread v (x,u)).1 := by
    simp [Int.toNat_of_nonneg hx, spread]
  rw [← he, Int.toNat_natCast]

theorem spread_injective [NeZero h] (C : Cylinder (G × ZMod h)) (P : CarryDigits v) :
    Set.InjOn (spread v) (↑(C.marks ×ˢ P.points) : Set ((ℤ × G × ZMod h) × ℕ)) := by
  rintro ⟨x,u⟩ hx ⟨y,w⟩ hy he
  obtain ⟨hx,hu⟩ := mem_product.mp hx
  obtain ⟨hy,hw⟩ := mem_product.mp hy
  have h1 := (C.bounds _ hx).1
  have h2 := (C.bounds _ hy).1
  have hh := congrArg (fun z : ℤ × G ↦ z.1.toNat) he
  rw [spread_height _ _ _ h1, spread_height _ _ _ h2] at hh
  obtain ⟨huv,hz⟩ := same_anchor x.2.2.val_lt y.2.2.val_lt hh
  obtain ⟨ha,hb⟩ := same_anchor (P.bounded u hu) (P.bounded w hw) huv
  exact Prod.ext (Prod.ext (by omega) (Prod.ext (congrArg Prod.snd he)
    (ZMod.val_injective h hz))) hb

theorem Tracked.spread [NeZero h] [DecidableEq G] {C : Cylinder (G × ZMod h)} (hC : C.Tracked n q B)
    (P : CarryDigits v) (hv : 0 < v) (S : Cylinder G) (hL : S.length = C.length*v*h)
    (hM : S.marks = (C.marks ×ˢ P.points).image (Cylinder.spread v)) :
    S.Tracked n q B := by
  classical
  obtain ⟨l,hl,he,hf⟩ := hC
  have hh := NeZero.pos h
  refine ⟨l*v*h, by positivity, by rw [hL,he]; ring,fun f hp ↦ ?_⟩
  have vol : (S.length : ℝ)*Fintype.card G =
      ((C.length : ℝ)*Fintype.card (G × ZMod h))*v := by
    rw [hL,Fintype.card_prod,ZMod.card]
    push_cast
    ring
  have rep : (∑ y ∈ S.marks, f (y.1.toNat / (l*v*h))) =
      (∑ x ∈ C.marks, f (x.1.toNat / l)) * P.points.card := by
    rw [hM,sum_image (spread_injective C P),sum_product,sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    have each (u : ℕ) (hu : u ∈ P.points) :
        f ((Cylinder.spread v (x,u)).1.toNat / (l*v*h)) = f (x.1.toNat / l) := by
      rw [spread_height _ _ _ (C.bounds _ hx).1, mul_comm (l*v) h, ← Nat.div_div_eq_div_mul,
          recover_anchor x.2.2.val_lt, mul_comm l v, ← Nat.div_div_eq_div_mul,
          recover_anchor (P.bounded u hu)]
    rw [sum_congr rfl each, sum_const,nsmul_eq_mul,mul_comm]
  rw [rep,vol]
  have hc := C.pos
  exact (hf f hp).trans (replicate P hv (sum_nonneg fun _ _ ↦ hp _) (by positivity))

end Cylinder
end SparseRulers
