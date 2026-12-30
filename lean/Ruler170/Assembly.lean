module

public import Ruler170.Endpoint

/-!
# Scalar implications of the analytic estimates

All variables here are real numbers. These theorems check the interval cover,
the signs in the final sum and what equality forces. They do not prove the
analytic estimates for measures. In particular they introduce no identification
of the reference mass with the combinatorial limit.
-/
@[expose] public section
noncomputable section

namespace Ruler170.Assembly

/-- Exact cutoff of a two-component kernel of width `d`. -/
def cut (d : ℝ) : ℝ := 0.95 * (0.055 / d)^2

/-- The window ending at `hi` is read from high to low. The last lower
endpoint `lo` is included even if there are no internal cuts. -/
def covered (v lo hi : ℝ) : List ℝ → Prop
  | [] => lo ≤ v ∧ v ≤ hi
  | x :: xs => (x ≤ v ∧ v ≤ hi) ∨ covered v lo x xs

theorem adjacent {v lo hi : ℝ} (h : lo ≤ v) (h' : v ≤ hi) (xs : List ℝ) :
    covered v lo hi xs := by
  induction xs generalizing hi with
  | nil => exact ⟨h, h'⟩
  | cons x xs ih =>
    rw [covered]
    rcases le_total x v with e | e
    · exact Or.inl ⟨e, h'⟩
    · exact Or.inr (ih e)

/-- Internal cuts in the five Legendre and twenty-six two-component rows. -/
def legendreCuts : List ℝ := [0.00001122, 0.00000651, 0.0000015, 0.000000449]

def mixtureCuts : List ℝ :=
  [430, 516, 620, 744, 892, 1070, 1284, 1540, 1848, 2218, 2662, 3194, 3832,
   4598, 5518, 6622, 7946, 9536, 11444, 13732, 16478, 19774, 23728, 28474,
   34168].map cut

theorem endpoints :
    0 < cut 41002 ∧ cut 41002 < cut 20000 ∧ cut 20000 = 0.000000000007184375 ∧
    cut 20000 < cut 358 ∧ cut 358 < 0.0000163 := by
  norm_num [cut]

/-- Every admissible variance belongs to a row, with zero handled separately.
All common endpoints are covered by both of their closed intervals. -/
theorem coverage {v : ℝ} (h : 0 ≤ v) (h' : v ≤ 0.0000163) :
    v = 0 ∨ covered v (cut 358) 0.0000163 legendreCuts ∨
      covered v (cut 41002) (cut 358) mixtureCuts ∨ (0 < v ∧ v ≤ cut 20000) := by
  rcases h.eq_or_lt with e | e
  · exact Or.inl e.symm
  right
  rcases le_total (cut 358) v with a | a
  · exact Or.inl (adjacent a h' legendreCuts)
  right
  rcases le_total (cut 41002) v with b | b
  · exact Or.inl (adjacent b a mixtureCuts)
  exact Or.inr ⟨e, b.trans endpoints.2.1.le⟩

/-- D1 and D7 put `a₁ + γ - a` in the rectangle used for the cluster estimate. -/
theorem rectangle {a a₁ γ : ℝ} (ha : 0.6266007 ≤ a) (ha' : a ≤ 0.6266008)
    (h₁ : 0.621922 ≤ a₁) (h₂ : a₁ + γ ≤ 81 / 128) (hg : 0 ≤ γ) :
    -0.004679 ≤ a₁ + γ - a ∧ a₁ + γ - a ≤ 0.006212 := by
  constructor <;> linarith

/-- A coarse enclosure already suffices to separate the two squared masses. -/
theorem cutoff {m : ℝ} (hm : 0 < m) (hu : m ≤ 1.56101782110330) :
    0.00000000219 < 2.43677664 - m^2 := by
  have e := pow_le_pow_left₀ hm.le hu 2
  linarith

/-- The unsmoothed term `s` in the cluster estimate and the gap cost `C`.
At zero variance the cost does not matter. -/
def row (v α s C : ℝ) : Prop :=
  (v = 0 ∧ 1.906 * α^2 ≤ s) ∨
  (cut 358 ≤ v ∧ v ≤ 0.0000163 ∧ 0.3042 * v ≤ s ∧ C ≤ 0.00044696) ∨
  (cut 41002 ≤ v ∧ v ≤ cut 358 ∧ 0.2086 * v ≤ s ∧ C ≤ 0.00021847) ∨
  (0 < v ∧ v ≤ cut 20000 ∧ 0.250501 * v ≤ s ∧ C ≤ 0.00021847)

/-- Positive reserve common to all the smoothing regimes. -/
theorem margin {v α s C : ℝ} (h : row v α s C) :
    0 ≤ v ∧ 0.20735 * v + (if v = 0 then 1.906 * α^2 else 0) ≤ s - 5.70 * C * v := by
  obtain ⟨h₁, h₂, _, h₃, _⟩ := endpoints
  rcases h with ⟨rfl, hs⟩ | ⟨hv, _, hs, hc⟩ | ⟨hv, _, hs, hc⟩ | ⟨hv, _, hs, hc⟩
  · simpa using hs
  · have p := ((h₁.trans h₂).trans h₃).trans_le hv
    refine ⟨p.le, ?_⟩
    rw [ite_eq_right p.ne']
    linarith only [hs, p, mul_le_mul_of_nonneg_right hc p.le]
  · have p := h₁.trans_le hv
    refine ⟨p.le, ?_⟩
    rw [ite_eq_right p.ne']
    linarith only [hs, p, mul_le_mul_of_nonneg_right hc p.le]
  · refine ⟨hv.le, ?_⟩
    rw [ite_eq_right hv.ne']
    linarith only [hs, hv, mul_le_mul_of_nonneg_right hc hv.le]

/-- The coefficients of the second projection cancel exactly.
`q` is the squared weighted norm, and `x` and `y` are the projection squares.
`E` includes the positive dual term paired with the excess measure. -/
theorem reserve {v α s C γ q x y B G E : ℝ}
    (h : row v α s C) (hg : γ ≤ 0.004416) (hq : 0 ≤ q)
    (cluster : s + (0.041-0.0158)*q + x + 0.25*y ≤ B)
    (gap : -5.70*C*v - (0.010+γ)*q - 0.5*x - 0.20*y ≤ G)
    (excess : -(0.00894+0.00107)*q - 0.3*x - 0.05*y ≤ E) :
    0.20735*v + (if v = 0 then 1.906*α^2 else 0) + 0.000774*q + 0.2*x ≤ B+G+E := by
  linarith only [(margin h).2, mul_le_mul_of_nonneg_right hg hq, cluster, gap, excess]

/-- Final sign argument, keeping the positive pieces needed in the equality case.
The lower bound `0 ≤ w` excludes the other branch of the quadratic inequality. -/
theorem conclude {m w v α q x z : ℝ} (hm : 0 < m) (hw : 0 ≤ w)
    (hv : 0 ≤ v) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (h : 0.20735*v + (if v = 0 then 1.906*α^2 else 0) + 0.000774*q + 0.2*x +
        z^2/(2*m) ≤ (w-m) + (w-m)^2/(2*m)) :
    m ≤ w ∧ (w = m → v = 0 ∧ α = 0 ∧ q = 0 ∧ x = 0 ∧ z = 0) := by
  have hz : 0 ≤ z^2/(2*m) := by positivity
  have hα : 0 ≤ (if v = 0 then 1.906*α^2 else (0 : ℝ)) := by
    split <;> positivity
  constructor
  · have key : 0 ≤ (w-m) + (w-m)^2/(2*m) := by linarith
    have mul : 0 ≤ (w-m) * (w+m) := by
      have hh := mul_nonneg key (show 0 ≤ 2*m by positivity)
      rw [add_mul, div_mul_cancel₀ _ (by positivity : 2*m ≠ 0)] at hh
      linarith only [hh]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left mul (by positivity : 0 < w + m))
  · rintro rfl
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at h
    have h₀ : v = 0 := by linarith
    rw [ite_eq_left h₀] at h
    have ha : α^2 = 0 := by linarith [sq_nonneg α]
    have he : z^2 / (2*w) = 0 := by linarith [sq_nonneg α]
    have ez := (div_eq_zero_iff.mp he).resolve_right (by positivity)
    exact ⟨h₀, sq_eq_zero_iff.mp ha, by linarith, by linarith, sq_eq_zero_iff.mp ez⟩

/-- Direct composition of the dual inequality and the three estimates.
The symbols `B G E` are the cluster, gap and corrected excess contributions,
`z` is the excess mass, and `w m` are the competitor and reference masses. -/
theorem from_estimates {m w v α s C γ q x y B G E z : ℝ} (hm : 0 < m) (hw : 0 ≤ w)
    (h : row v α s C) (hg : γ ≤ 0.004416) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (dual : B+G+E + z^2/(2*m) ≤ (w-m) + (w-m)^2/(2*m))
    (cluster : s + (0.041-0.0158)*q + x + 0.25*y ≤ B)
    (gap : -5.70*C*v - (0.010+γ)*q - 0.5*x - 0.20*y ≤ G)
    (excess : -(0.00894+0.00107)*q - 0.3*x - 0.05*y ≤ E) :
    m ≤ w ∧ (w = m → v = 0 ∧ α = 0 ∧ q = 0 ∧ x = 0 ∧ z = 0) := by
  apply conclude hm hw (margin h).1 hq hx
  exact (add_le_add_left (reserve h hg hq cluster gap excess) _).trans dual

/-- On the other side of the mass cutoff no local estimate is needed. -/
theorem above_cutoff {m w : ℝ} (hm : 0 < m) (hu : m ≤ 1.56101782110330)
    (hw : 0 ≤ w) (hs : 2.43677664 < w^2) : m < w := by
  by_contra! h
  linarith [cutoff hm hu, pow_le_pow_left₀ hw h 2]

end Ruler170.Assembly
end
