module

public import Ruler170.Uniform

/-!
# The transpose equation throughout the window

Two separate inputs concern the linear operator on a neighbourhood and the
residual of the patched trial multiplier. Existence, uniqueness and the
bounds used in the variational argument are consequences.
-/

@[expose] public section
open MeasureTheory Set Filter
noncomputable section

namespace Ruler170.Stationary
variable {a s r b : ℝ} {w h f g v q : ℝ → ℝ}

theorem Candidate.height (c : Candidate a s f) (t : ℝ) : |f t| ≤ 1.75 := by
  rw [abs_of_nonneg (c.nonneg _)]
  apply (c.profile.bound t).trans
  rw [div_le_iff₀ c.atom_pos]
  linarith only [(abs_le.mp c.atom).1]

theorem adj_sub (hf : Piece s f) (hw : Piece r w) (hq : Piece r q) (x : ℝ) :
    adj a f (w-q) x = adj a f w x - adj a f q x := by
  unfold adj symm
  simp only [Pi.sub_apply,sub_mul,mul_sub]
  rw [integral_sub (hw.kernel_int hf x) (hq.kernel_int hf x)]
  ring

theorem adj_change {a' : ℝ} (hf : Piece s f) (hg : Piece b g) (hq : Piece r q)
    {A B C : ℝ} (ha : |a-a'| ≤ A) (hb : ∀ t, |f t - g t| ≤ B)
    (hc : ∀ t, |q t| ≤ C) (x : ℝ) :
    |adj a f q x - adj a' g q x| ≤ A*C + size q*(B+B) := by
  let e (t : ℝ) := f (x-t)-g (x-t) + (f (x+t)-g (x+t))
  have E : adj a f q x - adj a' g q x = (a-a')*q x + pair q e := by
    unfold adj symm pair
    rw [add_sub_add_comm, ← integral_sub (hq.kernel_int hf x) (hq.kernel_int hg x),sub_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp [e]
    ring
  rw [E]
  refine (abs_add_le _ _).trans (add_le_add ?_ (pair_left hq.integrable (fun t ↦ ?_)))
  · rw [abs_mul]
    exact mul_le_mul ha (hc x) (abs_nonneg _) ((abs_nonneg _).trans ha)
  · exact (abs_add_le _ _).trans (add_le_add (hb _) (hb _))

structure AdjInverse (a s : ℝ) (f : ℝ → ℝ) : Prop where
  onto : ∀ F : ℝ → ℝ, Measurable F → (∃ B : ℝ, ∀ t ∈ Icc s 1, |F t| ≤ B) →
    ∃ w, Piece s w ∧ ∀ t ∈ Icc s 1, adj a f w t = F t
  norm : ∀ w, Piece s w → ∀ E : ℝ, 0 ≤ E →
    (∀ t ∈ Icc s 1, |adj a f w t| ≤ E) → ∀ t, |w t| ≤ 4.984*E

/-- All tests involve trial data or the *linear* transpose on the given
neighbourhood. The patch can depend on the specified boundary. -/
structure Multipliers (h v : ℝ → ℝ) : Prop where
  base : Family h
  piece : Piece b₀ v
  height : ∀ t, |v t| ≤ 1.3
  edge : ∀ x ∈ axis, corr v h x ≤ 0.899
  patch : ∀ s ∈ axis, ∃ q, Piece s q ∧ (∀ t, |q t| ≤ 1.3) ∧
    (∀ t ∈ Icc s 1, 0.16 ≤ q t) ∧ (∀ t, 0.160297 ≤ t → q t = v t) ∧
    (∀ x ∈ Icc s 1, |adj a₀ h q x - 1| ≤ 0.00084)
  inverse : ∀ s ∈ axis, ∀ (a : ℝ) (f : ℝ → ℝ), Piece s f →
    |a-a₀| ≤ 0.00036 → (∀ t, |f t - h t| ≤ 0.00381) → AdjInverse a s f

namespace Multipliers
variable (data : Multipliers h v)
include data

theorem inv (c : Candidate a s f) : AdjInverse a s f :=
  data.inverse _ c.start _ _ c.piece (data.base.full c).1 (data.base.full c).2

theorem exists_unique (c : Candidate a s f) : ∃! w, Adjoint a s f w := by
  obtain ⟨u,hp,he⟩ := (data.inv c).onto (fun _ ↦ 1) measurable_const
    ⟨1,fun t _ ↦ le_of_eq (abs_one)⟩
  refine ⟨u,⟨hp.bdd,hp.meas,hp.off,he⟩,?_⟩
  intro w dw
  have H := (data.inv c).norm _ (dw.piece.sub hp) 0 le_rfl (by
    intro t ht
    rw [adj_sub c.piece dw.piece hp, he t ht,show adj a f w t = 1 from dw.eqn _ ht]
    simp)
  funext t
  specialize H t
  rw [Pi.sub_apply,mul_zero] at H
  exact sub_eq_zero.mp (abs_nonpos_iff.mp H)

theorem comparison (c : Candidate a s f) (d : Adjoint a s f w) :
    (∀ x ∈ Icc s 1, 0 < w x) ∧ (∀ t, |w t| ≤ 1.35) ∧ size (w-v) ≤ 0.043 := by
  obtain ⟨q,hq,hQ,hp,he,hr⟩ := data.patch _ c.start
  obtain ⟨ha,hf⟩ := data.base.full c
  have hs := hq.size_le c.start (by norm_num) hQ
  have hv := data.base.central.fine.base
  have H := (data.inv c).norm _ (d.piece.sub hq) 0.010 (by norm_num) (by
    intro x hx
    rw [adj_sub c.piece d.piece hq,show adj a f w x = 1 from d.eqn _ hx,abs_sub_comm]
    have L := adj_change c.piece hv hq ha hf hQ x
    linarith only [abs_sub_le (adj a f q x) (adj a₀ h q x) 1,L,hs,hr x hx])
  have close (t : ℝ) : |w t - q t| ≤ 0.05 := (H t).trans (by norm_num)
  have bd (t : ℝ) : |w t| ≤ 1.35 := by
    have hh := abs_sub_le (w t) (q t) 0
    rw [sub_zero,sub_zero] at hh
    linarith only [hh,close t,hQ t]
  refine ⟨fun x hx ↦ ?_,bd,?_⟩
  · linarith only [(abs_le.mp (close x)).1,hp x hx]
  · have low := (axis_left c.start d.piece).sub (axis_left centre_mem data.piece)
    refine (low.strip (A := 0.05) (B := 2.65) (by norm_num) (by norm_num) ?_ ?_).trans (by norm_num)
    · intro t ht
      simpa only [Pi.sub_apply,he _ ht] using close t
    · intro t _
      exact (abs_sub _ _).trans ((add_le_add (bd t) (data.height t)).trans (by norm_num))

theorem edge_le (c : Candidate a s f) (d : Adjoint a s f w) {x : ℝ} (hx : x ∈ axis) :
    corr w f x ≤ 1 := by
  have hw := axis_left c.start d.piece
  have hf := axis_left c.start c.piece
  have hv := axis_left centre_mem data.piece
  have hh := axis_left centre_mem data.base.central.fine.base
  have E := hf.corr_size c.height (hw.sub hv).integrable x
  have L := (hf.sub hh).corr_size (data.base.full c).2 hv.integrable x
  rw [hw.corr_sub_left hv hf] at E
  rw [hv.corr_sub_right hf hh] at L
  have A := (data.comparison c d).2.2
  have B := data.piece.size_le centre_mem (by norm_num) data.height
  linarith only [data.edge x hx,(abs_le.mp E).2,(abs_le.mp L).2,A,B]

end Multipliers
end Ruler170.Stationary
#print axioms Ruler170.Stationary.Multipliers.exists_unique
#print axioms Ruler170.Stationary.Multipliers.edge_le
