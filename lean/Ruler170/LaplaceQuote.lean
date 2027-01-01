module

public import Ruler170.LaplaceSecond

/-!
# Using previously separated factors as linear constraints in a later row
-/

@[expose] public section
open Real MeasureTheory Set
namespace Ruler170.Harmonic.Laplace
open Ruler170.Borel Ruler170.Branches Ruler170.Branches.Trees
open Ruler170.Branches.Trees.Turn SparseRulers

def leftCode (w : ℤ) : Panel := fun p ↦ Word.scale ((CosInt.S:ℤ)*w) (.below (20+p))

noncomputable section

def Quote (μ : Measure ℝ) [IsFiniteMeasure μ] (w : Panel) (r : ℝ) : Prop :=
  ∃ F : Test, Minor w F.val ∧ action μ F ≤ r

theorem plane_bound {X Y M : ℝ} (p : 0 ≤ M) (h : X^2+Y^2 ≤ M^2) (z : ℂ) :
    plane X Y z ≤ M*‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg p (norm_nonneg _))
  rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  have k := mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))
  unfold plane
  linarith only [k,sq_nonneg (X*z.im - Y*z.re)]

namespace Quote
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : Panel} {u v : ℝ}

theorem add (h : Quote μ a u) (k : Quote μ b v) : Quote μ (plus a b) (u+v) := by
  obtain ⟨f,s,x⟩ := h
  obtain ⟨g,t,y⟩ := k
  exact ⟨f+g,s.add t,by rw [map_add]; exact add_le_add x y⟩

theorem zero : Quote μ (flatPanel (.const 0)) 0 := ⟨0,Minor.zero,by rw [map_zero]⟩

theorem start (h : LeftMass μ) {w : ℤ} (e : w ≤ 0) : Quote μ (leftCode w) ((w:ℝ)*0.5) := by
  refine ⟨(w:ℝ) • left 0.1,Minor.window w,?_⟩
  rw [map_smul,smul_eq_mul,left_eval]
  exact mul_le_mul_of_nonpos_left h (by exact_mod_cast e)

variable {j : Gaussian} {T : Trace} {r : ℕ} (ok : Allowed j) (h : T.Valid j)
    (l : ‖point j‖ ≤ (r:ℝ)) (m : r ≤ 200)
    (s : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1)

include ok h l m s in
theorem front (X Y : ℤ) : Quote μ (projCode T.lx T.ly X Y r)
    (plane X Y (P μ (point j))) :=
  ⟨view _ _ _ continuous_id,view_minor continuous_id
    (proj_minor direct ok l m X Y h.1 h.2.1),(view_P s _ _ _).le⟩

include ok h l m s in
theorem back (X Y : ℤ) : Quote μ (projCode T.rx T.ry X Y r)
    (plane X Y (Q μ (point j))) := by
  have t : Continuous (fun x : ℝ ↦ 1-x) := by fun_prop
  exact ⟨view _ _ _ t,view_minor t (proj_minor reverse ok l m X Y h.2.2.1 h.2.2.2.1),
    (view_Q s _ _ _).le⟩

include ok h l m s in
theorem box (X Y : ℤ) {q : ℝ} (g : ‖Q μ (point j)‖ ≤ q) :
    Quote μ (projCode T.rx T.ry X Y r) ((|(X:ℝ)|+|(Y:ℝ)|)*q) := by
  obtain ⟨f,k,p⟩ := back ok h l m s X Y
  exact ⟨f,k,p.trans ((le_abs_self _).trans ((plane_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left g (by positivity))))⟩

end Quote

theorem quoted {μ : Measure ℝ} [IsFiniteMeasure μ] (hf : Feasible μ)
    (hc : (μ.real (Icc 0 1))^2 ≤ 2.43677664)
    {Γ : Context} {path : List Slice} {L : Leaf} {k : ℤ} {A B : Panel} {u v : ℝ}
    (c : Assumptions μ (fold μ) Γ) (h : ∀ d ∈ path, d.atom ∈ Γ ∧ d.belt ∈ Γ)
    (e : L.issue library.read path k A B = true) (d : Quote μ A u) (w : Quote (fold μ) B v) :
    (k:ℝ) ≤ u+v := by
  obtain ⟨f,r,i⟩ := d
  obtain ⟨g,t,j⟩ := w
  have b := Leaf.issued (F := f) (G := g) shared Even.supplied h e r t
  exact (b.sound (frame _ hf hc) c (mem_ae_iff.mpr hf.1) (supported hf)).trans (add_le_add i j)

end
end Ruler170.Harmonic.Laplace
open Ruler170.Harmonic.Laplace
#check @Quote.front
#check @Quote.box
#check @quoted
#print axioms Quote.front
#print axioms Quote.box
#print axioms quoted
