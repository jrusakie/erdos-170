module

public import Ruler170.FocusMoment

/-! Efectos de la asignación de nudos sobre los dos extremos y los conos.
Las ventanas de la medida plegada que terminan en uno son cerradas. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Steps

def gate (k x y : ℕ) : Steps :=
  (prefixCode k (-(x:ℤ))).join (interval (4000-k) 4000 (-(y:ℤ)))

def wedge (rev : Bool) (k i j x y : ℕ) : Steps :=
  if rev then
    (interval (4000-k) 4000 (-(x:ℤ))).join (interval (4000-j) (4000-i) y)
  else
    (prefixCode k (-(x:ℤ))).join (interval i j y)

noncomputable section

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {i j k x y d : ℕ}

theorem flip_edge (h : k ≤ 4000) : edge (4000-k) = 1-edge k := by
  unfold edge
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem right_inside (k : ℕ) : Ioc (edge k) 1 ⊆ strip true k 4000 := by
  rw [strip,prefix_one]
  intro z hz
  have p : 0 ≤ edge k := by unfold edge; positivity
  exact ⟨⟨p.trans hz.1.le,hz.2⟩,fun a ↦ hz.1.not_ge (prefix_large _ _ a).2⟩

theorem tail_eq (h : k < 4000) : strip false k 4000 = Icc (edge k) 1 := by
  rw [strip,prefix_one,prefixSet,ite_eq_right]
  · have p : 0 ≤ edge k := by unfold edge; positivity
    ext z
    constructor
    · rintro ⟨⟨a,b⟩,n⟩
      exact ⟨le_of_not_gt fun c ↦ n ⟨a,c⟩,b⟩
    exact fun r ↦ ⟨⟨p.trans r.1,r.2⟩,fun a ↦ a.2.not_ge r.1⟩
  simp [closedAt,h.ne]

theorem gate_pay (hf : Feasible μ) (a : 0 < k) (b : k ≤ 4000)
    (e : 1000*d^2 ≤ x*y*k) : Cash true μ (gate k x y) (-(d:ℝ)) := by
  apply ((Cash.prefixPay true μ k (-(x:ℤ))).join
    (Cash.intervalPay true μ (Nat.sub_le 4000 k) (-(y:ℤ)))).relax
  have h : 0 < edge k := by unfold edge; positivity
  have t : edge k ≤ 1 := (div_le_one (by norm_num : (0:ℝ)<4000)).mpr (by exact_mod_cast b)
  have f := ends_weighted hf h t (Nat.cast_nonneg x) (Nat.cast_nonneg y)
  have E : 1000*(d:ℝ)^2 ≤ (x:ℝ)*y*k := by exact_mod_cast e
  have g : (d:ℝ) ≤ 2*√((x:ℝ)*y*edge k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    unfold edge
    linarith only [E]
  have P := measureReal_mono (μ := μ) (prefix_small true k)
  have Q := measureReal_mono (μ := μ) (right_inside (4000-k))
  rw [flip_edge b] at Q
  push_cast
  linarith only [f,g,mul_le_mul_of_nonneg_left P (Nat.cast_nonneg x),
    mul_le_mul_of_nonneg_left Q (Nat.cast_nonneg y)]

theorem wedge_pay {s B : ℕ} (hf : Feasible μ) (rev : Bool) (a : 0 < k) (b : i < j)
    (c : k+j ≤ 4000) (e : s+k+j ≤ 4000)
    (w : (C:ℝ)*(fold μ).real (strip false s 4000) ≤ B)
    (d : 0 < x)
    (p : y*(C*(k+j-i)+2000*B) ≤ x*C*k) :
    Cash true μ (wedge rev k i j x y) 0 := by
  have pk : 0 < edge k := by unfold edge; positivity
  have uj : edge k+edge j ≤ 1 := by
    have l : (k:ℝ)+j ≤ 4000 := by exact_mod_cast c
    unfold edge
    linarith only [l]
  have kt : edge k ≤ 1 := by
    have q : 0 ≤ edge j := by unfold edge; positivity
    linarith only [q,uj]
  have r : 0 < (C:ℝ) := by norm_num [C]
  have v : (fold μ).real (Icc (1-edge k-edge j) 1) ≤ (B:ℝ)/C := by
    rw [tail_eq (by omega : s < 4000)] at w
    have l : (s:ℝ)+k+j ≤ 4000 := by exact_mod_cast e
    have z : edge s ≤ 1-edge k-edge j := by unfold edge; linarith only [l]
    exact (measureReal_mono (Icc_subset_Icc_left z)).trans ((le_div_iff₀' r).mpr w)
  have dx : (0:ℝ) < x := by exact_mod_cast d
  have cost : (y:ℝ)/x * (edge k+edge j-edge i+(B:ℝ)/C/2) ≤ edge k := by
    have t : (y:ℝ)*(C*((k:ℝ)+j-i)+2000*B) ≤ (x:ℝ)*C*k := by
      have m : (y:ℝ)*((C:ℝ)*((k+j-i:ℕ):ℝ)+2000*B) ≤ (x:ℝ)*C*k := by exact_mod_cast p
      rwa [Nat.cast_sub (by omega : i ≤ k+j),Nat.cast_add] at m
    unfold edge
    field_simp
    linarith only [t]
  have z := cones hf pk kt (show 0 ≤ edge i by unfold edge; positivity)
    (edge_strict b) uj v (div_nonneg (Nat.cast_nonneg y) dx.le) cost
  rw [div_mul_eq_mul_div,div_le_iff₀ dx,div_mul_eq_mul_div,div_le_iff₀ dx] at z
  unfold wedge
  split
  · apply ((Cash.intervalPay true μ (Nat.sub_le 4000 k) (-(x:ℤ))).join
      (Cash.intervalPay true μ (Nat.sub_le_sub_left b.le 4000) (y:ℤ))).relax
    have m := measureReal_mono (μ := μ) (strip_large true (4000-j) (4000-i))
    have n := measureReal_mono (μ := μ) (right_inside (4000-k))
    rw [flip_edge (by omega : j ≤ 4000),flip_edge (by omega : i ≤ 4000)] at m
    rw [flip_edge (by omega : k ≤ 4000)] at n
    push_cast
    linarith only [z.2,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg y),
      mul_le_mul_of_nonneg_right n dx.le]
  apply ((Cash.prefixPay true μ k (-(x:ℤ))).join
    (Cash.intervalPay true μ b.le (y:ℤ))).relax
  have m := measureReal_mono (μ := μ) (strip_large true i j)
  have n := measureReal_mono (μ := μ) (prefix_small true k)
  push_cast
  linarith only [z.1,mul_le_mul_of_nonneg_left m (Nat.cast_nonneg y),
    mul_le_mul_of_nonneg_right n dx.le]

end
end Ruler170.Focus
open Ruler170.Focus
#print axioms gate_pay
#print axioms wedge_pay
