module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Linear maps for simultaneous hyperplane covers

Each block has one central coordinate and one coordinate per baseline vertex. A graph can
intersect one prescribed scalar graph in a line while avoiding all the others. The central
coordinate and the sum over the other coordinates enforce these conditions simultaneously.
-/

namespace SparseRulers.Pencil

open Finset

abbrev Block (E B : Type*) := E × (B → E)

def diagonal {E B : Type*} (x : E) : Block E B := (x, fun _ ↦ x)

section
variable {F E B : Type*} [Field F] [Field E] [Algebra F E] [Fintype B] [DecidableEq B]

/-- Projection along the prescribed vector in the chosen coordinate. In every other coordinate,
the difference between two distinct slopes is invertible. -/
noncomputable def correction (s : B → E) (b : B) (w : E) (f : Module.Dual F E)
    (i : B) : E →ₗ[F] E :=
  if i = b then LinearMap.id - f.smulRight w else (s b - s i) • LinearMap.id

noncomputable def blockMap (s : B → E) (b : B) (w : E) (f : Module.Dual F E) :
    Block E B →ₗ[F] Block E B where
  toFun x := (s b * x.1 + ∑ i, (x.2 i - x.1),
    fun i ↦ s i * x.2 i + correction s b w f i x.1)
  map_add' x y := by
    apply Prod.ext
    · change _ * (x.1 + y.1) + ∑ i, ((x.2 i + y.2 i) - (x.1 + y.1)) = _
      simp only [add_sub_add_comm, Finset.sum_add_distrib, mul_add, Prod.fst_add]
      abel
    · funext i
      change _ * (x.2 i + y.2 i) + correction s b w f i (x.1 + y.1) = _
      simp only [map_add, mul_add, Prod.snd_add, Pi.add_apply]
      abel
  map_smul' t x := by
    apply Prod.ext
    · change _ * (t • x.1) + ∑ i, (t • x.2 i - t • x.1) = _
      simp [Algebra.smul_def, mul_sub, ← Finset.mul_sum, mul_add, mul_left_comm]
    · funext i
      change _ * (t • x.2 i) + correction s b w f i (t • x.1) =
        t • (s i * x.2 i + correction s b w f i x.1)
      rw [map_smul, smul_add, mul_smul_comm]

def tip (b : B) (w : E) : Block E B := (0, Pi.single b w)

/-- At the distinguished slope the additional coordinate must vanish, and all block
coordinates coincide on the prescribed line. -/
theorem at_chosen {s : B → E} (hs : Function.Injective s) {b : B} {w : E}
    {f : Module.Dual F E} (hf : f w = 1) {x : Block E B} {c : F}
    (h : blockMap s b w f x + c • tip b w = s b • x) :
    c = 0 ∧ ∃ t : F, x = t • diagonal w := by
  have arm (i : B) := congrArg (fun z : Block E B ↦ z.2 i) h
  have hb := arm b
  change s b * x.2 b + correction s b w f b x.1 + c • (tip b w).2 b = s b * x.2 b at hb
  simp [correction, tip] at hb
  have hproj : x.1 - f x.1 • w + c • w = 0 := by linear_combination hb
  have hc := congrArg f hproj
  simp [map_sub, map_add, map_smul, hf] at hc
  subst c
  have hdiff (i : B) (hi : i ≠ b) : x.2 i = x.1 := by
    have he := arm i
    change s i * x.2 i + correction s b w f i x.1 + (0 : F) • _ = s b * x.2 i at he
    simp [correction, hi] at he
    apply (mul_left_cancel₀ (sub_ne_zero.mpr (hs.ne hi.symm)) : _)
    linear_combination -he
  have hsum := congrArg Prod.fst h
  change s b * x.1 + ∑ i, (x.2 i - x.1) + (0 : F) • (0 : E) = s b * x.1 at hsum
  simp only [zero_smul, add_zero, add_eq_left] at hsum
  have hb' : x.2 b = x.1 := by
    rw [Finset.sum_eq_single b (fun i _ hi ↦ by simp [hdiff i hi]) (by simp)] at hsum
    exact sub_eq_zero.mp hsum
  have hx : x.1 = f x.1 • w := by simpa using sub_eq_zero.mp (by simpa using hproj)
  refine ⟨rfl, f x.1, Prod.ext hx ?_⟩
  funext i
  change x.2 i = f x.1 • w
  by_cases hi : i = b
  · simpa [hi, hb'] using hx
  · rw [hdiff i hi, hx.symm]

/-- At any other slope the two graphs meet only in zero. -/
theorem at_other {s : B → E} (hs : Function.Injective s) {b j : B} (hj : j ≠ b)
    {w : E} {f : Module.Dual F E} {x : Block E B} (h : blockMap s b w f x = s j • x) :
    x = 0 := by
  have arm (i : B) := congrArg (fun z : Block E B ↦ z.2 i) h
  have hroot : x.1 = 0 := by
    have he := arm j
    change s j * x.2 j + correction s b w f j x.1 = s j * x.2 j at he
    simpa [correction, hj, sub_ne_zero.mpr (hs.ne hj.symm)] using he
  have hz (i : B) (hi : i ≠ j) : x.2 i = 0 := by
    have he := arm i
    change s i * x.2 i + correction s b w f i x.1 = s j * x.2 i at he
    rw [hroot, map_zero, add_zero] at he
    exact (mul_eq_zero.mp (by linear_combination he : (s i - s j) * x.2 i = 0)).resolve_left
      (sub_ne_zero.mpr (hs.ne hi))
  have hsum := congrArg Prod.fst h
  change s b * x.1 + ∑ i, (x.2 i - x.1) = s j * x.1 at hsum
  simp only [hroot, sub_zero, mul_zero, zero_add] at hsum
  rw [Finset.sum_eq_single j (fun i _ hi ↦ hz i hi) (by simp)] at hsum
  refine Prod.ext hroot (funext fun i ↦ ?_)
  by_cases hi : i = j
  · simpa [hi] using hsum
  · exact hz i hi

end
end SparseRulers.Pencil
