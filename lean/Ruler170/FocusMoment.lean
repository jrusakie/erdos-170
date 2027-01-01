module

public import Ruler170.FocusFund
public import Ruler170.Windows

/-! El segundo momento del frente se lee como un polinomio exacto.
No se paga una segunda interpolación, ni se incluye el punto 1/20. -/

@[expose] public section
open Real MeasureTheory Measure Set
namespace Ruler170.Focus
open Ruler170.Harmonic Ruler170.Harmonic.Laplace SparseRulers
open Ruler170.Windows

def patchWord (f : ℕ → ℤ) : ℕ → Word
  | 0 => .const 0
  | n+1 => (patchWord f n).add (.scale (f n) ((Word.below (n+1)).sub (.below n)))

def C : ℕ := 10^14

def anchor (p : ℤ) (j : ℕ) := 10000*(j:ℤ)-p

def moment (p : ℤ) : Quad :=
  let X := anchor p
  let B (j : ℕ) := -6*(S:ℤ)*X j^2
  let T (j : ℕ) := -12*(S:ℤ)*X j*X (j+1)
  ⟨patchWord B 50,patchWord (fun i ↦ B i+T i) 50,
    patchWord (fun i ↦ B (i+1)+T i) 50,patchWord (fun i ↦ B (i+1)) 50⟩

def assessMoment (t : Tile) (p : ℤ) (n : ℕ) (w : Steps) (l : ℤ) :=
  t.cleared.good && assess (combine (curve t.cleared) (moment p)) n w l

theorem patchWord_rep (f : ℕ → ℤ) (m : ℕ) :
    (patchWord f m).Rep (fun i ↦ if i < m then f i else 0) := by
  induction m with
  | zero => simpa [patchWord] using Word.rep_const 0
  | succ n ih =>
    have e := ih.add (((Word.rep_below (n+1)).sub (Word.rep_below n)).scale (f n))
    have z (i : ℕ) : (if i < n then f i else 0) +
        f n*((if i < n+1 then 1 else 0)-(if i < n then 1 else 0)) =
        (if i < n+1 then f i else 0) := by
      rcases lt_trichotomy i n with h|rfl|h
      · simp [h,show i<n+1 by omega]
      · simp
      simp [show ¬i<n+1 by omega,show ¬i<n by omega]
    simp only [z] at e
    exact e

noncomputable section

def centre (p : ℤ) := (p:ℝ)/10^7
def penalty (p : ℤ) := (Ico (0:ℝ) (1/20)).indicator (fun x ↦ -(C:ℝ)*(x-centre p)^2)

theorem conditional {j i : ℕ} {x : ℝ} (t : i < 4) (m : Slot true x (4*j+i)) :
    x ∈ Ico (0:ℝ) (1/20) ↔ j < 50 := by
  have E : prefixSet true 200 = Ico 0 (1/20) := by
    rw [prefixSet,ite_eq_right (by decide : ¬closedAt true 200 = true)]
    norm_num [edge]
  rw [← E,m.cut]
  omega

theorem moment_value (p : ℤ) {j i : ℕ} {u v : ℝ} (t : i < 4) (e : u+v=1)
    (m : Slot true (place j v) (4*j+i)) :
    (moment p).Value j u v (6*(S:ℝ)*penalty p (place j v)) := by
  let X := anchor p
  let B (j : ℕ) := -6*(S:ℤ)*X j^2
  let T (j : ℕ) := -12*(S:ℤ)*X j*X (j+1)
  have w (f : ℕ → ℤ) := aligned (patchWord_rep f 50) j
  have d : (moment p).Entry j _ _ _ _ :=
    ⟨w B,w (fun i ↦ B i+T i),w (fun i ↦ B (i+1)+T i),w (fun i ↦ B (i+1))⟩
  refine ⟨_,_,_,_,d,?_⟩
  by_cases a : j < 50
  · rw [penalty,indicator_of_mem ((conditional t m).mpr a)]
    simp only [ite_eq_left a,B,T,X,anchor,place,centre,C]
    push_cast
    rw [show u=1-v by linarith only [e]]
    ring
  rw [penalty,indicator_of_notMem (mt (conditional t m).mp a)]
  simp [a]

theorem moment_ok (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℤ) :
    Board true μ (moment p) (-(C:ℝ)*second μ (centre p)) := by
  have i : IntegrableOn (fun x ↦ -(C:ℝ)*(x-centre p)^2) (Ico (0:ℝ) (1/20)) μ :=
    (second_int μ (centre p)).const_mul _
  refine ⟨penalty p,i.integrable_indicator measurableSet_Ico,?_,?_⟩
  · rw [penalty,integral_indicator measurableSet_Ico,integral_const_mul]
    exact le_rfl
  intro j a u v _ t _ _ e m
  exact ⟨_,moment_value p t e m,le_rfl⟩

theorem moment_lower {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    {t : Tile} {r s : ℝ} {w : Steps} {l p : ℤ} {n : ℕ}
    (h : Fund μ t r) (d : Cash true μ w s) (g : assessMoment t p n w l = true) :
    μ.real univ*l ≤ (r + -(C:ℝ)*second μ (centre p))+s := by
  rw [assessMoment,Bool.and_eq_true] at g
  exact Board.lower (mem_ae_iff.mpr hf.1) ((h.board true g.1).join (moment_ok μ p)) d g.2

end
end Ruler170.Focus
open Ruler170.Focus
#check @moment_lower
#print axioms moment_lower
