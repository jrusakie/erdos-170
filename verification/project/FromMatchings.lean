module

public import ProjectedCylinder
public import SparseRulers.Reduce
public import SparseRulers.Repair

@[expose] public section

/-! # Complete ordinary rulers from the disjoint pairs in a finite sample -/

namespace SparseRulers

open Filter Topology

/-- A continuous strict bound at zero still holds at some positive tolerance. -/
theorem exists_pos_of_margin {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (h : f 0 < c) :
    ∃ x > 0, f x < c := by
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), f x < c := hf.continuousAt.eventually_lt continuousAt_const h
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ/2, by positivity, hd ?_⟩
  simpa [Metric.mem_ball, abs_of_pos hδ] using (show δ/2 < δ by linarith)

/-- Any strict margin above the limiting repair estimate for one vector cylinder suffices. -/
theorem Cylinder.rulers_of_vector {q t : ℕ} [NeZero q] (C : Cylinder (Fin t → ZMod q)) {c : ℝ}
    (hc : (C.mass + 6*Real.sqrt (2*C.loss + 5/C.length))^2 < c) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ, IsRuler N A ∧ (A.card : ℝ)^2 ≤ c*N := by
  let f (x : ℝ) := ((1+x)*(C.mass+x) + 6*Real.sqrt (2*C.loss + 5/C.length + 2*x))^2
  obtain ⟨x, hx, hm⟩ := exists_pos_of_margin (f := f) (by dsimp [f]; fun_prop)
    (by simpa [f] using hc)
  obtain ⟨S, hlen, hmass, hloss⟩ := C.reduce_vector (AddEquiv.refl _) x hx
  have hn : 0 < (C.length : ℝ) := by exact_mod_cast C.pos
  have hi : 1 / (S.length : ℝ) ≤ 1 / (C.length : ℝ) :=
    one_div_le_one_div_of_le hn (by exact_mod_cast hlen)
  apply S.rulers_of_repair_margin hx _ L
  apply lt_of_le_of_lt _ hm
  apply (sq_le_sq₀ (by unfold mass; positivity) (by dsimp [f, mass]; positivity)).mpr
  apply add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity))
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  simp only [div_eq_mul_inv] at hi hloss ⊢
  linarith only [hi, hloss]

/-- Finite matching hypotheses, with every coordinate removed and every positive distance
through the terminal distance measured inside the specified span. -/
theorem rulers_of_matchings {n q : ℕ} [Fact q.Prime] (hn : 0 < n) (B J : Finset ℕ)
    (hB : B ⊆ Finset.range n) (hJ : J ⊆ Finset.range n)
    (edges : (d : J) → Bool × Option (ZMod q) ↪ B)
    (lengths : ∀ d i, (edges d (true,i)).val = (edges d (false,i)).val + d.val)
    {m e c : ℝ} (hm : B.card / Real.sqrt ((n : ℝ)*q) ≤ m)
    (he : 1 - J.card / (n : ℝ) + (q+1) / ((q : ℝ)*(q-1)) + (q+1) / (q : ℝ)^3 ≤ e)
    (hc : (m + 6*Real.sqrt (2*e + 5/n))^2 < c) (L : ℕ) :
    ∃ N > L, ∃ A : Finset ℕ, IsRuler N A ∧ (A.card : ℝ)^2 ≤ c*N := by
  obtain ⟨t, C, hlen, hw, hl⟩ := Projection.project_matchings hn B J hB hJ edges lengths
  apply C.rulers_of_vector _ L
  apply lt_of_le_of_lt _ hc
  have hM : 0 ≤ C.mass := by unfold Cylinder.mass; positivity
  have hm' := hw.trans hm
  have := hM.trans hm'
  apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
  rw [hlen]
  exact add_le_add hm' (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hl.trans he]))
    (by norm_num))

end SparseRulers

#print axioms SparseRulers.rulers_of_matchings
