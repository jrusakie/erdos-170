module

public import Ruler170.Corrected

/-!
# Decimal consequences of the rational two-function test

The input contains no exact solution. The 21-piece trial data are checked
over the rationals by `checks/precision.py`. This module proves what the
four residuals and the trial integrals imply about the exact solution.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary

def mass100 : ℝ := 1.5610178211032992034381358678503554035819193116616322848211588752847767704832974733100177208633419958
def square100 : ℝ := 2.4367766378020918359347398468983648734513196693862175510555666044646892105613646494239398369853095452
def atom50 : ℝ := 0.62660077361009238625512363220770380079579977094593
def boundary50 : ℝ := 0.16019716051723549163002297770994088699587684208436
def mid103 : ℝ := mass100 + 3.72e-101

/-- Specifications for one approximate pair. The last three fields involve
only the input numbers and the two finite trial functions. -/
structure Hundred (u s : ℝ) (g q : ℝ → ℝ) : Prop where
  point : DualPoint u s g q 1e-57
  atom : atom50 + 1e-52 < u ∧ u < atom50 + 1e-50 - 1e-52
  boundary : boundary50 + 1e-52 < s ∧ s < boundary50 + 1e-50 - 1e-52
  test : |corrected u g q - mid103| ≤ 1e-104

def Places (z : ℝ) : Prop :=
  mass100 < z ∧ z < mass100 + 1e-100 ∧ square100 < z^2 ∧ z^2 < square100 + 1e-100

theorem places_of_close {c : ℝ} (h : |c-mid103| < 2e-104) : Places c := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have H : mid103 - 2e-104 < c := by linarith
  have G : c < mid103 + 2e-104 := by linarith
  have p : 0 < mid103 - 2e-104 := by norm_num [mid103,mass100]
  have L : mass100 < mid103 - 2e-104 := by norm_num [mid103,mass100]
  have U : mid103+2e-104 < mass100+1e-100 := by norm_num [mid103,mass100]
  refine ⟨L.trans H, G.trans U, ?_, ?_⟩
  · have K : square100 < (mid103 - 2e-104)^2 := by norm_num [mid103,mass100,square100]
    exact K.trans (pow_lt_pow_left₀ H p.le (by decide))
  · have K : (mid103 + 2e-104)^2 < square100 + 1e-100 := by norm_num [mid103,mass100,square100]
    exact (pow_lt_pow_left₀ G (p.trans H).le (by decide : (2:ℕ) ≠ 0)).trans K

variable {a b s u : ℝ} {w h p v f g q : ℝ → ℝ}

theorem Hundred.enclosure (T : Hundred u s g q) (data : Arc h v p) (S : Solution a b f w) :
    Places (mass a f) ∧ atom50 < a ∧ a < atom50+1e-50 ∧
    boundary50 < b ∧ b < boundary50+1e-50 := by
  obtain ⟨hx,hb,hm⟩ := T.point.near_root data S
  refine ⟨places_of_close ?_,?_,?_,?_,?_⟩
  · linarith only [hm,T.test,abs_sub_le (mass a f) (corrected u g q) mid103]
  · linarith only [(abs_le.mp hx).1,T.atom.1]
  · linarith only [(abs_le.mp hx).2,T.atom.2]
  · linarith only [(abs_le.mp hb).1,T.boundary.1]
  · linarith only [(abs_le.mp hb).2,T.boundary.2]

theorem Hundred.digits (T : Hundred u s g q) (data : Arc h v p) : Places number := by
  obtain ⟨a,b,f,w,S,H⟩ := data.number_spec.1
  rw [H]
  exact (T.enclosure data S).1

end Ruler170.Stationary
#print axioms Ruler170.Stationary.Hundred.digits
