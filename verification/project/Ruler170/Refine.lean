module

public import IntegerSeries

@[expose] public section

/-!
# An integer step profile gives an unconditional upper bound

Repeat each cell r times, add r copies of the atom at site zero, and
apply the finite scan inequality with only the final strip missing.
The two neighbouring lag conditions are the endpoints of linear
interpolation. No numerical or measure hypothesis is used here.
-/
namespace Ruler170.Refinement
open SparseRulers SparseRulers.Reference SparseRulers.IntegerSeries Finset

def lag (m : ℕ) (v : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ i ∈ range (m-d), v i * v (i+d)

def expand (r A : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ :=
  v (i/r) + if i=0 then r*A else 0

def mass (m A : ℕ) (v : ℕ → ℕ) : ℕ := A + ∑ i ∈ range m, v i

theorem padded {m : ℕ} {v : ℕ → ℕ} (h : ∀ i, m ≤ i → v i = 0) (d : ℕ) :
    lag m v d = ∑ i ∈ range m, v i * v (i+d) := by
  apply sum_subset (range_mono (Nat.sub_le m d))
  intro i _ hi
  simp only [mem_range] at hi
  rw [h (i+d) (by omega), mul_zero]

theorem blocks (m r : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (m*r), f i = ∑ j ∈ range m, ∑ s ∈ range r, f (j*r+s) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem split_index {r s : ℕ} (hr : 0 < r) (hs : s < r) (j : ℕ) :
    (j*r+s)/r = j := by
  rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hs,
    zero_add]

theorem expand_zero {m r : ℕ} {v : ℕ → ℕ} (h : ∀ i, m ≤ i → v i = 0)
    (hm : 0 < m) (hr : 0 < r) (A : ℕ) (i : ℕ) (hi : m*r ≤ i) :
    expand r A v i = 0 := by
  have hp := (Nat.mul_pos hm hr).trans_le hi
  rw [expand, if_neg hp.ne', add_zero, h _ ((Nat.le_div_iff_mul_le hr).mpr hi)]

theorem expand_sum {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (v : ℕ → ℕ) (A : ℕ) :
    ∑ i ∈ range (m*r), expand r A v i = r * mass m A v := by
  unfold expand mass
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (Nat.mul_pos hm hr)),
    blocks m r (fun i => v (i/r)), mul_add, add_comm _ (r*A), mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  change (∑ s ∈ range r, v ((j*r+s)/r)) = r * v j
  calc
    _ = ∑ _s ∈ range r, v j := by
      exact sum_congr rfl fun s hs => congrArg v (split_index hr (mem_range.mp hs) j)
    _ = _ := by simp

private theorem two_pieces {r a b : ℕ} (hr : 0 < r) (hb : b < r)
    (j : ℕ) (v : ℕ → ℕ) :
    ∑ s ∈ range r, v ((j*r+s)/r) * v ((j*r+s+(a*r+b))/r) =
    (r-b) * (v j * v (j+a)) + b * (v j * v (j+(a+1))) := by
  let f := fun s => v ((j*r+s)/r) * v ((j*r+s+(a*r+b))/r)
  have he : ∑ s ∈ range r, f s =
      (∑ s ∈ range (r-b), f s) + ∑ s ∈ range b, f (r-b+s) := by
    rw [← sum_range_add, Nat.sub_add_cancel hb.le]
  change ∑ s ∈ range r, f s = _
  rw [he]
  congr 1
  · calc
      _ = ∑ _s ∈ range (r-b), v j * v (j+a) := by
        apply sum_congr rfl
        intro s hs
        have := mem_range.mp hs
        dsimp only [f]
        rw [split_index hr (by omega : s < r),
          show j*r+s+(a*r+b) = (j+a)*r+(s+b) by ring, split_index hr (by omega : s+b < r)]
      _ = _ := by simp
  · calc
      _ = ∑ _s ∈ range b, v j * v (j+(a+1)) := by
        apply sum_congr rfl
        intro s hs
        have := mem_range.mp hs
        dsimp only [f]
        rw [split_index hr (by omega : r-b+s < r),
          show j*r+(r-b+s)+(a*r+b) = (j+(a+1))*r+s by
            rw [add_mul, add_mul, one_mul]
            omega,
          split_index hr (by omega : s < r)]
      _ = _ := by simp

theorem interpolation {m r a b : ℕ} {v : ℕ → ℕ} (h : ∀ i, m ≤ i → v i = 0)
    (hm : 0 < m) (hr : 0 < r) (hb : b < r) (A : ℕ) :
    (r-b) * (lag m v a + A*v a) + b * (lag m v (a+1) + A*v a) ≤
      lag (m*r) (expand r A v) (a*r+b) := by
  have he : (∑ i ∈ range (m*r), v (i/r) * v ((i+(a*r+b))/r)) =
      (r-b)*lag m v a + b*lag m v (a+1) := by
    rw [blocks m r (fun i => v (i/r) * v ((i+(a*r+b))/r)), padded h a, padded h (a+1),
      mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => two_pieces hr hb j v
  rw [padded (expand_zero h hm hr A)]
  calc
    _ = (r-b)*lag m v a + b*lag m v (a+1) + r*A*v a := by
      rw [mul_add,mul_add,add_add_add_comm,← add_mul,Nat.sub_add_cancel hb.le,mul_assoc]
    _ = ∑ i ∈ range (m*r), (v (i/r) + if i=0 then r*A else 0) *
        v ((i+(a*r+b))/r) := by
      simp only [add_mul, sum_add_distrib, he, ite_mul, zero_mul, sum_ite_eq',
        if_pos (mem_range.mpr (Nat.mul_pos hm hr)),zero_add, split_index hr hb a]
    _ ≤ _ := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem refined_score {m r A B : ℕ} {v : ℕ → ℕ} (h : ∀ i, m ≤ i → v i = 0)
    (hm : 0 < m) (hr : 0 < r)
    (hv : ∀ i < m, ∀ e < 2, B ≤ lag m v (i+e) + A*v i) (d : ℕ) (hd : d < m*r) :
    r*B ≤ lag (m*r) (expand r A v) d := by
  let a := d/r
  let b := d%r
  have hb : b < r := Nat.mod_lt d hr
  have ha : a < m := (Nat.div_lt_iff_lt_mul hr).mpr hd
  have he : a*r+b = d := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [← he]
  exact le_trans (by rw [← add_mul,Nat.sub_add_cancel hb.le] : r*B ≤ (r-b)*B + b*B)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ (hv a ha 0 (by decide)))
      (Nat.mul_le_mul_left _ (hv a ha 1 (by decide)))).trans (interpolation h hm hr hb A))

theorem scan_bound {m r A B : ℕ} {v : ℕ → ℕ} (h : ∀ i, m ≤ i → v i = 0)
    (hm : 0 < m) (hr : 0 < r) (hp : 0 < B)
    (hv : ∀ i < m, ∀ e < 2, B ≤ lag m v (i+e) + A*v i) :
    rulerConstant ≤ (mass m A v : ℝ) / Real.sqrt ((m:ℝ)*B) +
       2 * Real.sqrt (1/((m:ℝ)*r)) := by
  let n := m*r
  let K := r * mass m A v
  let w := expand r A v
  let f : Fin n → ℕ := fun i => w i
  have hn : 0 < n := Nat.mul_pos hm hr
  have hf : f ∈ piAntidiag (univ : Finset (Fin n)) K := by
    simp only [mem_piAntidiag, mem_univ, imp_true_iff, and_true]
    exact (Fin.sum_univ_eq_sum_range w n).trans (expand_sum hm hr v A)
  have hlo : r*B ≤ best n (n-1) K := by
    refine le_trans ?_ (Finset.le_sup (f := score (n-1)) hf)
    unfold score
    apply (Finset.le_inf'_iff _ _).mpr
    intro d hd
    have dd : d < n := by simp only [mem_range] at hd; omega
    exact (refined_score h hm hr hv d dd).trans_eq
      (Fin.sum_univ_eq_sum_range (fun i => w i * w (i+d)) (n-d)).symm
  have hb : 0 < best n (n-1) K := lt_of_lt_of_le (Nat.mul_pos hr hp) hlo
  apply (scan_measure hn (Nat.sub_lt hn (by decide : 0 < 1)) ⟨f,hf⟩ hb).trans
  apply add_le_add
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hp' : 0 < (B:ℝ) := by exact_mod_cast hp
    have ht : (r:ℝ)*B ≤ best n (n-1) K := by exact_mod_cast hlo
    apply (div_le_div_of_nonneg_left (Nat.cast_nonneg K) (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht hn'.le))).trans_eq
    dsimp only [n,K]
    push_cast
    rw [show (m:ℝ)*r*(r*B) = (r:ℝ)^2*(m*B) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr'.le]
    exact mul_div_mul_left _ _ hr'.ne'
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have he : (m:ℝ)*r = n := by simp [n]
    rw [he,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_div,div_self hn'.ne',
      sub_sub_cancel]

/-- A finite collection of integer inequalities suffices at every refinement.
The last strip has vanishing cost. -/
theorem profile_bound {m A B : ℕ} {v : ℕ → ℕ} (h : ∀ i, m ≤ i → v i = 0)
    (hm : 0 < m) (hp : 0 < B)
    (hv : ∀ i < m, ∀ e < 2, B ≤ lag m v (i+e) + A*v i) :
    rulerConstant ≤ (mass m A v : ℝ) / Real.sqrt ((m:ℝ)*B) := by
  by_contra! hlt
  let δ := (rulerConstant - (mass m A v : ℝ) / Real.sqrt ((m:ℝ)*B))/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hlt)
  obtain ⟨r, hr⟩ := exists_nat_gt (1/δ^2)
  have hr' : 0 < (r:ℝ) := (by positivity : 0 < 1/δ^2).trans hr
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi : Real.sqrt (1/((m:ℝ)*r)) < δ := by
    rw [Real.sqrt_lt' hd]
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < δ^2)).mp hr).trans_le
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr'.le hm') (sq_nonneg _))
  have hs := scan_bound h hm (by exact_mod_cast hr' : 0 < r) hp hv
  dsimp only [δ] at hi
  linarith

end Ruler170.Refinement
