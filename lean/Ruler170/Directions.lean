module

public import Ruler170.Factorization

/-!
# Two orthogonal directions and a residual component

All functions here are bounded Borel signals, integrable on the
line. A function given on a bounded interval is extended by zero.
Neither an ambient basis nor a separability hypothesis is needed.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Ruler170.Shares
open Ruler170.Borel Ruler170.Spectral

def dot (f g : ℝ → ℝ) := ∫ x, f x * g x

variable {f g h : ℝ → ℝ}

theorem symm (f g : ℝ → ℝ) : dot f g = dot g f := by
  unfold dot
  simp_rw [mul_comm (f _) (g _)]

theorem square (f : ℝ → ℝ) : dot f f = Spectral.weight f := by simp [dot,Spectral.weight,pow_two]

theorem dot_nonneg (f : ℝ → ℝ) : 0 ≤ dot f f :=
  integral_nonneg fun _ ↦ mul_self_nonneg _

theorem prod (p : Signal f) (q : Signal g) : Integrable fun x ↦ f x * g x :=
  Borel.product p.first ⟨_,q.good⟩

theorem scaled (a : ℝ) (p : Signal f) : Signal (a • f) :=
  ⟨p.good.smul a,p.first.const_mul a⟩

theorem plus (p : Signal f) (q : Signal g) : Signal (f+g) :=
  ⟨p.good.add q.good,p.first.add q.first⟩

theorem dot_sub (p : Signal f) (q : Signal g) (r : Signal h) :
    dot f (g-h) = dot f g - dot f h := by
  simp only [dot,Pi.sub_apply,mul_sub]
  rw [integral_sub (prod p q) (prod p r)]

theorem dot_add (p : Signal f) (q : Signal g) (r : Signal h) :
    dot f (g+h) = dot f g + dot f h := by
  simp only [dot,Pi.add_apply,mul_add]
  rw [integral_add (prod p q) (prod p r)]

theorem dot_mul (f g : ℝ → ℝ) (a : ℝ) : dot f (a • g) = a * dot f g := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem mul_dot (f g : ℝ → ℝ) (a : ℝ) : dot (a • f) g = a * dot f g := by
  rw [symm,dot_mul,symm]

structure Axes where
  u : ℝ → ℝ
  v : ℝ → ℝ
  one : Signal u
  two : Signal v
  uu : dot u u = 1
  uv : dot u v = 0
  vv : dot v v = 1

namespace Axes
variable (A : Axes)

def away (f : ℝ → ℝ) := f - dot A.u f • A.u - dot A.v f • A.v

theorem signal (p : Signal f) : Signal (A.away f) :=
  (p.sub (scaled _ A.one)).sub (scaled _ A.two)

theorem orthogonal (p : Signal f) : dot A.u (A.away f) = 0 ∧ dot A.v (A.away f) = 0 := by
  have E := symm A.v A.u
  simp only [away,dot_sub A.one (p.sub (scaled _ A.one)) (scaled _ A.two),
    dot_sub A.two (p.sub (scaled _ A.one)) (scaled _ A.two),
    dot_sub A.one p (scaled _ A.one),dot_sub A.two p (scaled _ A.one),
    dot_mul,E,A.uu,A.uv,A.vv]
  constructor <;> ring

theorem decomposition (p : Signal f) (q : Signal g) :
    dot (A.away f) (A.away g) =
      dot f g - dot A.u f * dot A.u g - dot A.v f * dot A.v g := by
  have h := A.signal q
  obtain ⟨m,n⟩ := A.orthogonal q
  have E : dot (A.away f) (A.away g) = dot f (A.away g) := by
    rw [symm]
    change dot (A.away g) (f - dot A.u f • A.u - dot A.v f • A.v) = _
    rw [dot_sub h (p.sub (scaled _ A.one)) (scaled _ A.two),
      dot_sub h p (scaled _ A.one),dot_mul,dot_mul,symm _ A.u,symm _ A.v,m,n,symm f]
    ring
  rw [E,away,dot_sub p (q.sub (scaled _ A.one)) (scaled _ A.two),
    dot_sub p q (scaled _ A.one),dot_mul,dot_mul,symm f A.u,symm f A.v]
  ring

theorem energy (p : Signal f) :
    Spectral.weight (A.away f) =
    Spectral.weight f - dot A.u f ^ 2 - dot A.v f ^ 2 := by
  simp only [← square,A.decomposition p p,pow_two]

end Axes
end Ruler170.Shares
#print axioms Ruler170.Shares.Axes.decomposition
