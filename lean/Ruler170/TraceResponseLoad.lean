module

public import Ruler170.TraceResponseShift

/-! Coste de comparar la carga exacta con las tablas sobre el soporte común. -/

@[expose] public section
open Real MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Borel
variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

/-- Se paga el error uniforme sólo en el dominio efectivo y la longitud
    del añadido por separado. -/
theorem freeze_size {v g : ℝ → ℝ} {M e : ℝ} (V : Piece b₀ v) (G : Piece b g)
    (m : ∀ t, |v t| ≤ M) (l : 0 ≤ e)
    (u : ∀ t ∈ Icc b 1, |g t - v (max b₀ t)| ≤ e)
    (sol : Solution a b h w) :
    size (g-v) ≤ 0.84 * e + 2.36e-39 * M := by
  let z := padded b v (v b₀)
  have Z : Piece b z := Pad.piece V b _
  have E := (G.sub Z).size_le sol.1.start l (fun t ↦ by
    by_cases c : t ∈ Icc b 1
    · rw [Pi.sub_apply,show z t = v (max b₀ t) from frozen c]
      exact u t c
    rw [(G.sub Z).off _ c,abs_zero]
    exact l)
  have B : size (g-v) ≤ size (g-z) + size (z-v) := by
    unfold size
    have d := (G.integrable.sub V.integrable).abs
    have k := (Z.integrable.sub V.integrable).abs
    rw [← integral_add (G.sub Z).integrable.abs k]
    apply integral_mono d ((G.sub Z).integrable.abs.add k)
    exact fun t ↦ abs_sub_le _ (z t) _
  exact B.trans (add_le_add E (sol.pad_cost V m))

theorem symm_left_change {b' : ℝ} {f g v : ℝ → ℝ}
    (F : Piece b f) (G : Piece b' g) (V : Piece b v) {M : ℝ}
    (m : ∀ t, |v t| ≤ M) (x : ℝ) :
    |symm f v x - symm g v x| ≤ size (f-g) * (M+M) := by
  have E : symm f v x - symm g v x = pair (f-g) (fun u ↦ v (x-u)+v (x+u)) := by
    unfold symm pair
    rw [← integral_sub (F.kernel_int V x) (G.kernel_int V x)]
    simp only [Pi.sub_apply,sub_mul]
  rw [E]
  exact pair_left (F.integrable.sub G.integrable) (fun t ↦
    (abs_add_le ..).trans (add_le_add (m _) (m _)))

theorem symm_right_change {b' : ℝ} {f g v : ℝ → ℝ}
    (F : Piece b f) (G : Piece b' g) (V : Piece b' v) {M : ℝ}
    (m : ∀ t, |v t| ≤ M) (x : ℝ) :
    |symm v f x - symm v g x| ≤ M * (size (f-g)+size (f-g)) := by
  let d := f-g
  have D : Integrable d := F.integrable.sub G.integrable
  have l := D.abs.comp_sub_left x
  have r := D.abs.comp_add_left x
  rw [symm,symm,← integral_sub (V.kernel_int F x) (V.kernel_int G x),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((l.add r).const_mul M) ?_).trans ?_
  · filter_upwards with t
    rw [Real.norm_eq_abs,← mul_sub,add_sub_add_comm,abs_mul]
    exact mul_le_mul (m t) (abs_add_le ..) (abs_nonneg _) ((abs_nonneg _).trans (m t))
  rw [integral_const_mul,integral_add' l r,
    integral_sub_left_eq_self (fun y ↦ |d y|) volume x,
    integral_add_left_eq_self (fun y ↦ |d y|) x]
  exact le_rfl

variable (P : Variation a b h p)
include S P

theorem symm_load_tables (t : ℝ) :
    |symm w p t - symm dual.val slope.val t| ≤ 4.528e-31 := by
  have T := verified_residuals.narrow.toTables
  have C := freeze_size T.dual S.2.1.piece T.height (by norm_num) S.w_close S
  have D := freeze_size T.slope.piece P.piece T.response (by norm_num) (S.p_close P) S
  have H := symm_left_change S.2.1.piece T.dual P.piece (S.p_top P) t
  have K := symm_right_change P.piece T.slope.piece T.dual T.height t
  apply (abs_sub_le _ (symm dual.val p t) _).trans
  linarith only [C,D,H,K]

theorem load_tables (x : ℝ) (hx : x ∈ Icc b 1) :
    |S.extension.val x + (∫ y, p y * S.extension.val (x-y)) -
      (dual.val (max b₀ x) + symm dual.val slope.val (max b₀ x))| ≤ 5.04e-31 := by
  rw [S.load_inner P hx,abs_le]
  constructor <;> linarith only [abs_le.mp (S.w_close x hx),abs_le.mp (S.symm_p_shift P hx),
    abs_le.mp (S.symm_load_tables P (max b₀ x))]

end Ruler170.Stationary.Solution
open Ruler170.Stationary.Solution
#check @load_tables
#print axioms freeze_size
#print axioms symm_load_tables
#print axioms load_tables
