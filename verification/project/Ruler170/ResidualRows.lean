module

public import Ruler170.Atoms

/-!
# A dual lower bound valid also at the break points

On each support point choose a single sequence of ordinary points.
At a jump the target may increase and a premise may decrease compared
to the corresponding limit. The two measures may use different choices.
-/

@[expose] public section
open Real MeasureTheory Measure Filter Set
open scoped Topology
noncomputable section

namespace Ruler170.Branches
open Ruler170.Borel

variable {ι : Type} [Fintype ι]

def Trace (O : Set ℝ) (f : Test) (F : ι → Test) :=
  ∀ x ∈ Icc (0:ℝ) 1, ∃ (u : ℕ → ℝ) (a : ℝ) (v : ι → ℝ),
    (∀ n, u n ∈ O) ∧ Tendsto (fun n ↦ f.val (u n)) atTop (𝓝 a) ∧
    a ≤ f.val x ∧ ∀ i, Tendsto (fun n ↦ (F i).val (u n)) atTop (𝓝 (v i)) ∧ (F i).val x ≤ v i

theorem residual {O : Set ℝ} {f : Test} {F : ι → Test} {w : ι → ℝ} {m : ℝ}
    (T : Trace O f F) (p : ∀ i, 0 ≤ w i)
    (b : ∀ t ∈ O, m ≤ f.val t - ∑ i, w i*(F i).val t) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    m ≤ f.val x - ∑ i, w i*(F i).val x := by
  obtain ⟨u,a,v,h,t,l,g⟩ := T x hx
  have E : Tendsto (fun n ↦ ∑ i, w i*(F i).val (u n)) atTop (𝓝 (∑ i, w i*v i)) :=
    tendsto_finsetSum _ (fun i _ ↦ (g i).1.const_mul (w i))
  have s : m ≤ a - ∑ i, w i*v i := ge_of_tendsto (t.sub E) (Eventually.of_forall (fun n ↦ b _ (h n)))
  exact s.trans (sub_le_sub l (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (g i).2 (p i)))

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w : ι → ℝ}

theorem integrate {f : Test} {F : ι → Test} {l M : ℝ}
    (u : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (c : μ.real univ ≤ M) (d : l ≤ 0)
    (b : ∀ t ∈ Icc (0:ℝ) 1, l ≤ f.val t - ∑ i, w i*(F i).val t) :
    M*l ≤ action μ f - ∑ i, w i*action μ (F i) := by
  let r := f - ∑ i, w i • F i
  have E : M*l ≤ action μ r := by
    refine (mul_le_mul_of_nonpos_right c d).trans ?_
    rw [← smul_eq_mul,← integral_const]
    refine integral_mono_ae (integrable_const _) ((good r).integrable _) ?_
    filter_upwards [u] with x hx
    simpa only [r,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using b x hx
  simpa only [r,map_sub,_root_.map_sum,_root_.map_smul,smul_eq_mul] using E

theorem dual {f g : Test} {F G : ι → Test} {b : ι → ℝ} {O P : Set ℝ} {M S l r : ℝ}
    (u : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (v : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1)
    (c : μ.real univ ≤ M) (d : ν.real univ ≤ S)
    (a : ∀ i, b i ≤ action μ (F i) + action ν (G i)) (p : ∀ i, 0 ≤ w i)
    (t : Trace O f F) (s : Trace P g G) (l₀ : l ≤ 0) (r₀ : r ≤ 0)
    (L : ∀ x ∈ O, l ≤ f.val x - ∑ i, w i*(F i).val x)
    (R : ∀ y ∈ P, r ≤ g.val y - ∑ i, w i*(G i).val y) :
    (∑ i, w i*b i) + M*l + S*r ≤ action μ f + action ν g := by
  have A := integrate u c l₀ (residual t p L)
  have B := integrate v d r₀ (residual s p R)
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ mul_le_mul_of_nonneg_left (a i) (p i)
  simp only [mul_add,Finset.sum_add_distrib] at H
  linarith only [A,B,H]

end Ruler170.Branches
#print axioms Ruler170.Branches.dual
