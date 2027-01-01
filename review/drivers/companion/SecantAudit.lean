module
public import Ruler170.RapidEmit

/- Private implications for the alternative rational proposal. No imported proof
   uses them. In particular neither the expansion nor the uniform error bound
   for the new oracle is an assumption of the limit theorem. -/

@[expose] public section
open Real Set
open Ruler170 Ruler170.Rapid Ruler170.Rapid.Control Ruler170.Rapid.Construct
noncomputable section
namespace SecantAudit

def down (w x : ℝ) : ℝ := (⌊x / w⌋ : ℝ) * w

theorem down_error {w : ℝ} (hw : 0 < w) (x : ℝ) :
    |down w x - x| ≤ w := by
  have hp := hw
  have lo := (le_div_iff₀ hp).mp (Int.floor_le (x / w))
  have hi := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / w))
  unfold down
  rw [abs_le]
  constructor <;> linarith only [lo,hi,hp]

theorem chord {w span t y slope u v : ℝ}
    (hw : 0 < w) (hg : 0 < span) (fit : 16777216*w^2 ≤ span) (ht : t ∈ Icc 0 w)
    (huv : w/4 ≤ u-v)
    (left : |u-y| ≤ span/512)
    (right : |v-y-slope*w| ≤ (span/512+1000000*w^2))
    (atRoot : |y+slope*t| ≤ 1000000*w^2) :
    |w*u/(u-v) - t| ≤ 0.49*span := by
  have ht0 := ht.1
  have ht1 := ht.2
  have p : 0 < u-v := by linarith only [hw,huv]
  have hw2 := sq_nonneg w
  have bound : |w*u - t*(u-v)| ≤ w*(span/512+2000000*w^2) := by
    have e : w*u - t*(u-v) = (w-t)*(u-y) + t*(v-y-slope*w) + w*(y+slope*t) := by ring
    rw [e]
    calc
      _ ≤ |(w-t)*(u-y)| + |t*(v-y-slope*w)| + |w*(y+slope*t)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (w-t)*(span/512) + t*(span/512+1000000*w^2) + w*(1000000*w^2) := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1),
          abs_of_nonneg ht0,abs_of_pos hw]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left right ht0)) (mul_le_mul_of_nonneg_left atRoot hw.le)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right ht1 hw2]
  rw [div_sub' p.ne',mul_comm (u-v) t,abs_div,abs_of_pos p,div_le_iff₀ p]
  linarith only [bound,mul_le_mul_of_nonneg_right huv hg.le,
    mul_le_mul_of_nonneg_left fit hw.le,mul_nonneg hw.le hg.le]

def newRight (l width span u v : ℝ) :=
  min (l+width) (max (l+span)
    (down (span/512) (l+width*u/(u-v)) + span/2))

theorem step (D : ℝ → ℝ) {l b w span B u v : ℝ}
    (hw : 0 < w) (hg : 0 < span) (thin : span ≤ w)
    (fit : 16777216*w^2 ≤ span) (hb : b ∈ Icc l (l+w))
    (zero : D b = 0)
    (sec : 0.3*w ≤ D l - D (l+w))
    (expansion : ∀ t ∈ Icc 0 w, |D (l+t) - D l - B*t| ≤ 1000000*t^2)
    (left : |u-D l| ≤ span/512) (right : |v-D (l+w)| ≤ span/512) :
    let r := newRight l w span u v
    b ∈ Icc (r-span) r ∧ Icc (r-span) r ⊆ Icc l (l+w) := by
  have ht : b-l ∈ Icc 0 w := ⟨sub_nonneg.mpr hb.1,by linarith only [hb.2]⟩
  have p : w/4 ≤ u-v := by
    linarith only [sec,(abs_le.mp left).1,(abs_le.mp right).2,
      thin,hw]
  have t := expansion (b-l) ht
  rw [show l+(b-l)=b by ring,zero] at t
  have e := expansion w ⟨hw.le,le_rfl⟩
  have a : |v-D l-B*w| ≤ (span/512+1000000*w^2) := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp right).1,(abs_le.mp right).2,
      (abs_le.mp e).1,(abs_le.mp e).2]
  have h : |D l+B*(b-l)| ≤ 1000000*w^2 := by
    have hh := pow_le_pow_left₀ ht.1 ht.2 2
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2,hh]
  have s := chord hw hg fit ht p left a h
  let z := down (span/512) (l+w*u/(u-v))
  have adj : |z-b| ≤ span/2 := by
    have q := down_error (by positivity : 0 < span/512) (l+w*u/(u-v))
    rw [abs_le]
    unfold z
    constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2,
      (abs_le.mp s).1,(abs_le.mp s).2,hg]
  have v₁ : b ≤ newRight l w span u v :=
    le_min hb.2 (le_max_of_le_right (by change b ≤ z + span/2; linarith only [(abs_le.mp adj).1]))
  have v₂ : newRight l w span u v ≤ b + span := by
    apply (min_le_right _ _).trans
    change max _ (z + span/2) ≤ _
    exact max_le (by linarith only [hb.1]) (by linarith only [(abs_le.mp adj).2])
  have v₃ : l+span ≤ newRight l w span u v :=
    le_min (by linarith only [thin]) (le_max_left _ _)
  have v₄ : newRight l w span u v ≤ l+w := min_le_left _ _
  exact ⟨⟨by linarith only [v₂],v₁⟩,Icc_subset_Icc (by linarith only [v₃]) v₄⟩

/-- An arbitrary right-hand proposal with two separately controlled errors.
The reader evaluates its own residuals. The oracle hypotheses are sufficient
conditions for acceptance and are not passed to checkTape. -/
theorem accepted_proposal (T : TrialData) (n : ℕ) {a b U : ℝ} {h w g q : ℝ → ℝ}
    (sol : Stationary.Solution a b h w)
    (side : b ≤ (T.s:ℝ)) (gap : (T.s:ℝ)-b ≤ (tolerance n:ℝ)/2097152)
    (au : |U-a| ≤ (T.s:ℝ)-b)
    (bg : ∀ x ∈ Icc (T.s:ℝ) 1, |g x-h x| ≤ 14*((T.s:ℝ)-b))
    (bq : ∀ x ∈ Icc (T.s:ℝ) 1, |q x-w x| ≤ 3500*((T.s:ℝ)-b))
    (du : |(T.u:ℝ)-U| ≤ (tolerance n:ℝ)/1024)
    (dg : ∀ x ∈ Icc (T.s:ℝ) 1, |traceVal T.g x-g x| ≤ (tolerance n:ℝ)/1024)
    (dq : ∀ x ∈ Icc (T.s:ℝ) 1, |traceVal T.q x-q x| ≤ (tolerance n:ℝ)/1024) :
    ∃ z : ℚ, checkTape n T.tape = some z ∧ |(z:ℝ) - Exact.Short.answer| < (1/2:ℝ)^n := by
  have hn : 0 ≤ (tolerance n:ℝ) := by rw [tol]; positivity
  have small : (tolerance n:ℝ)/200 ≤ 0.000001 := by rw [tol]; linarith only [tol_small n]
  have H : Matches T.built a b h w ((tolerance n:ℝ)/200) := by
    refine ⟨by rwa [T.front],by rw [T.front]; linarith only [gap,hn],small,?_,?_,?_⟩
    · change |(T.u:ℝ)-a| ≤ _
      linarith only [du,au,abs_sub_le (T.u:ℝ) U a,gap,hn]
    · intro x hx
      rw [T.front] at hx
      rw [T.primary hx]
      linarith only [dg x hx,bg x hx,abs_sub_le (traceVal T.g x) (g x) (h x),gap,hn]
    · intro x hx
      rw [T.front] at hx
      rw [T.adjoint hx]
      linarith only [dq x hx,bq x hx,abs_sub_le (traceVal T.q x) (q x) (w x),gap,hn]
  have hpass := H.accepts sol T.layout (n:=n) (by linarith)
  refine ⟨_,?_,hpass.2⟩
  rw [check_eq,T.read_tape]
  exact hpass.1

end SecantAudit
#check @SecantAudit.step
#check @SecantAudit.accepted_proposal
#print axioms SecantAudit.down_error
#print axioms SecantAudit.chord
#print axioms SecantAudit.step
#print axioms SecantAudit.accepted_proposal
