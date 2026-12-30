module

public import Ruler170.FormError

/-!
# Oriented entries of the spatial kernel

Two endpoint weights determine a difference term or a sum term.
Cutting the weights back to the mesh makes them bounded on the
line without changing any quadratic evaluation on that mesh.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Forms
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares

def block (L R U : Test) (op : ℝ → ℝ → ℝ) (h : Measurable (Function.uncurry op)) : Array2 where
  val x y := L.val x * R.val y * U.val (op x y)
  meas := (((good L).meas.comp measurable_fst).mul ((good R).meas.comp measurable_snd)).mul
    ((good U).meas.comp h)
  bound := by
    obtain ⟨A,a⟩ := (good L).bdd
    obtain ⟨B,b⟩ := (good R).bdd
    obtain ⟨C,c⟩ := (good U).bdd
    have H := (abs_nonneg _).trans (a 0)
    refine ⟨A*B*C,fun x y ↦ ?_⟩
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (a x) (b y) (abs_nonneg _) H) (c _)
      (abs_nonneg _) (mul_nonneg H ((abs_nonneg _).trans (b 0)))

def product (f : ℝ → ℝ) (g : Test) := fun x ↦ f x * g.val x

theorem block_value {f : ℝ → ℝ} (a : Signal f) (L R U : Test) (op : ℝ → ℝ → ℝ)
    (h : Measurable (Function.uncurry op)) :
    (block L R U op h).value f =
      dot (product f L) (fun x ↦ ∫ y, product f R y * U.val (op x y)) := by
  rw [Array2.value,Array2.pair,integral_prod _ ((block L R U op h).integrable a a),dot]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [product,block]
  ring

def invRoot (b : ℝ) : Test :=
  ⟨mesh.indicator (fun x ↦ (√(Borel.weight b x))⁻¹),
    (restricted (Continuous.inv₀ (by unfold Borel.weight; fun_prop)
      (fun x ↦ (sqrt_pos_of_pos (weight_pos b x)).ne'))).good⟩

def posRoot (b : ℝ) : Test :=
  ⟨mesh.indicator (fun x ↦ √(Borel.weight b x)),
    (restricted (by unfold Borel.weight; fun_prop)).good⟩

variable (b : ℝ) (U : Test) {f : ℝ → ℝ}

theorem invRoot_eq (a : Frame f) : product f (invRoot b) = root b f := by
  funext x
  change f x * mesh.indicator (fun y ↦ (√(Borel.weight b y))⁻¹) x = f x / _
  by_cases e : x ∈ mesh
  · rw [indicator_of_mem e,div_eq_mul_inv]
  rw [a.off x e,zero_mul,zero_div]

theorem posRoot_eq (a : Frame f) : product f (posRoot b) = raised b f := by
  funext x
  change f x * mesh.indicator (fun y ↦ √(Borel.weight b y)) x = _ * f x
  by_cases e : x ∈ mesh
  · rw [indicator_of_mem e,mul_comm]
  rw [a.off x e,zero_mul,mul_zero]

def diffBlock := block (invRoot b) (invRoot b) U (· - ·) (measurable_fst.sub measurable_snd)
def lineBlock := block (posRoot b) (invRoot b) U (· + ·) (measurable_fst.add measurable_snd)

theorem diff_eval (a : Frame f) :
    (diffBlock b U).value f = differenceForm b U.val f := by
  refine (block_value a.signal (invRoot b) (invRoot b) U (· - ·)
    (measurable_fst.sub measurable_snd)).trans ?_
  rw [invRoot_eq b a]
  rfl

theorem sum_eval (a : Frame f) : (lineBlock b U).value f = lineForm b U.val f := by
  refine (block_value a.signal (posRoot b) (invRoot b) U (· + ·)
    (measurable_fst.add measurable_snd)).trans ?_
  rw [invRoot_eq b a,posRoot_eq b a]
  rfl

end Ruler170.Forms
#print axioms Ruler170.Forms.diff_eval
