module

public import Ruler170.LaplaceFirst

/-!
# Signed columns with two traces at a mesh node

Only the traces in the cell containing the argument are interpolated.
The endpoints need not carry equal values from adjacent cells.
-/

@[expose] public section
open Real Set
namespace Ruler170.Branches.Trees.Turn
open Ruler170.Borel CosInt

abbrev Panel := ℕ → Word

def plus (w z : Panel) : Panel := fun p ↦ (w p).add (z p)
def flatPanel (w : Word) : Panel := fun _ ↦ w
def accepts (w : Panel) := (w 0).accept && (w 1).accept

noncomputable section

def Minor (w : Panel) (f : ℝ → ℝ) : Prop :=
  ∃ l : ℕ → ℕ → ℤ, (∀ p, (w p).Rep (l p)) ∧
    ∀ x j, CellAt x j → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
    u * tick j + v * tick (j+1) = x →
    u * (l 0 j:ℝ) + v * (l 1 (j+1):ℝ) ≤ (S:ℝ)*f x

def Cost (f : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ j < 200, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
    u*f (tick j) + v*f (tick (j+1)) ≤ f (u*tick j+v*tick (j+1)) + e

theorem cost_of_bend {f : ℝ → ℝ} {M : ℝ} (h : Bend f M) :
    Cost f (M*(1/200)^2/8) := by
  intro j _ u v a b c
  simpa only [tick_step] using h (tick j) (tick (j+1)) u v a b c

namespace Minor

variable {w z : Panel} {f g : ℝ → ℝ}

theorem add (h : Minor w f) (k : Minor z g) : Minor (plus w z) (fun x ↦ f x + g x) := by
  obtain ⟨a,r,m⟩ := h
  obtain ⟨d,s,n⟩ := k
  refine ⟨fun p j ↦ a p j + d p j,fun p ↦ (r p).add (s p),?_⟩
  intro x j hx u v hu hv h₁ h₂
  rw [Int.cast_add,Int.cast_add]
  linarith only [m x j hx u v hu hv h₁ h₂,n x j hx u v hu hv h₁ h₂]

theorem of_nodes {e : ℝ} {l : ℕ → ℤ} {W : Word}
    (c : Cost f e) (h : W.Rep l)
    (b : ∀ j ≤ 200, (l j:ℝ) ≤ (S:ℝ)*(f (tick j)-e)) : Minor (flatPanel W) f := by
  refine ⟨fun _ ↦ l,fun _ ↦ h,?_⟩
  intro x j hx u v hu hv h₁ h₂
  have t := c j hx.bound u v hu hv h₁
  rw [h₂] at t
  have i := mul_le_mul_of_nonneg_left (b j hx.bound.le) hu
  have k := mul_le_mul_of_nonneg_left (b (j+1) hx.bound) hv
  linear_combination i + k + (S:ℝ) * t - (S:ℝ)*e * h₁

theorem of_steps {l : ℕ → ℕ → ℤ} (h : ∀ p, (w p).Rep (l p))
    (b : ∀ x j, CellAt x j → ∀ p, (l p (j+p):ℝ) ≤ (S:ℝ)*f x) : Minor w f := by
  refine ⟨l,h,?_⟩
  intro x j hx u v hu hv h₁ _
  have t := add_le_add (mul_le_mul_of_nonneg_left (b x j hx 0) hu)
    (mul_le_mul_of_nonneg_left (b x j hx 1) hv)
  rw [← add_mul,h₁,one_mul] at t
  exact t

theorem constant (a : ℤ) :
    Minor (flatPanel (.const ((S:ℤ)*a))) (fun _ ↦ (a:ℝ)) := by
  apply of_steps (l := fun _ _ ↦ (S:ℤ)*a) (fun _ ↦ Word.rep_const _)
  intros; simp

theorem zero : Minor (flatPanel (.const 0)) (fun _ ↦ 0) := by
  simpa using constant 0

theorem window (a : ℤ) :
    Minor (fun p ↦ Word.scale ((S:ℤ)*a) (.below (20+p)))
      (fun x ↦ (a:ℝ)*(left 0.1).val x) := by
  apply of_steps (l := fun p j ↦ if j < 20+p then (S:ℤ)*a else 0)
    (fun p ↦ Word.rep_initial _ _)
  intro x j h p
  have eq := h.objective
  simp only [add_lt_add_iff_right]
  split <;> rename_i k
  · rw [ite_eq_left k,Int.cast_natCast] at eq
    have e : (left 0.1).val x = 1 := by
      apply mul_left_cancel₀ den_pos.ne'
      rw [mul_one,← eq]
    simp [e]
  rw [ite_eq_right k,Int.cast_zero] at eq
  have e : (left 0.1).val x = 0 := by
    apply mul_left_cancel₀ den_pos.ne'
    rw [mul_zero,← eq]
  simp [e]

theorem nonneg (h : Minor w f) (a : accepts w = true) :
    ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x := by
  intro x hx
  obtain ⟨j,hj⟩ := covered hx
  obtain ⟨l,r,c⟩ := h
  rw [accepts,Bool.and_eq_true] at a
  let v := (x-tick j)/(tick (j+1)-tick j)
  have p : 0 < tick (j+1)-tick j := by rw [tick_step]; norm_num
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hj.range.1) p.le
  have hu : 0 ≤ 1-v := sub_nonneg.mpr ((div_le_one p).mpr (by linarith only [hj.range.2]))
  have eq : (1-v)*tick j+v*tick (j+1) = x := by
    unfold v; field_simp; ring
  have y := c x j hj (1-v) v hu hv (by ring) eq
  have i : (0:ℝ) ≤ l 0 j := by exact_mod_cast (r 0).nonneg a.1 j (by have := hj.bound; omega)
  have k : (0:ℝ) ≤ l 1 (j+1) := by
    exact_mod_cast (r 1).nonneg a.2 (j+1) (by have := hj.bound; omega)
  exact nonneg_of_mul_nonneg_right ((add_nonneg (mul_nonneg hu i) (mul_nonneg hv k)).trans y) pos

end Minor
end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#print axioms Minor.of_nodes
#print axioms Minor.window
#print axioms Minor.nonneg
