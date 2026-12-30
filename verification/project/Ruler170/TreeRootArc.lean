module

public import Ruler170.TreeTurn

/-!
# The two cuts at the root of the positive orientation

The ten intervals and the two linear targets come from report 2-1.
The second target is tested at its literal angle, with an explicit
bound for its distance from pi. No linear certificate is assumed valid
without a derivation.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees.RootArc
open Ruler170.Harmonic

def tone : ℝ := 9*freq/4

theorem tone_pos : 0 < tone := by unfold tone freq; norm_num

private theorem sin_upper {x : ℝ} (p : 0 ≤ x) (q : x ≤ 1) :
    sin x ≤ x-x^3/6+x^5/100 := by
  have h := sin_bound ((abs_of_nonneg p).trans_le q)
  rw [abs_of_nonneg p] at h
  linarith only [(abs_le.mp h).2]

theorem tone_sine : -0.6331 ≤ sin tone := by
  have s : sin 0.3427 ≤ 0.33604 :=
    (sin_upper (by norm_num) (by norm_num)).trans (by norm_num)
  have f : 0.17046 ≤ sin 0.17135 :=
    le_trans (by norm_num) (sin_ge_sub_cube (by norm_num))
  have c : cos 0.3427 ≤ 1-2*(0.17046:ℝ)^2 := by
    rw [show (0.3427:ℝ) = 2*0.17135 by norm_num,cos_two_mul_eq_one_sub]
    linarith only [pow_le_pow_left₀ (by norm_num) f 2]
  have u : sin 0.6854 ≤ 0.6331 := by
    rw [show (0.6854:ℝ) = 2*0.3427 by norm_num,sin_two_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left s (by norm_num)) c
      (cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith only [pi_gt_d6]) (by linarith only [pi_gt_d6])) (by norm_num)).trans
        (by norm_num)
  rw [show tone = (tone-3*π)+π+2*π by ring,sin_add_two_pi,sin_add_pi,neg_le_neg_iff]
  refine le_trans (sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_) u
  · unfold tone freq
    linarith only [pi_lt_d6]
  · linarith only [pi_gt_d6]
  · unfold tone freq
    linarith only [pi_gt_d6]

theorem tone_base : 0.2998 ≤ Harmonic.base tone := by
  have h : -0.12525 ≤ box tone := by
    rw [box,ite_eq_right tone_pos.ne',le_div_iff₀ tone_pos]
    exact le_trans (by unfold tone freq; norm_num : -0.12525*tone ≤ 2*(-0.6331))
      (mul_le_mul_of_nonneg_left tone_sine (by norm_num))
  have r : ratio tone = 81/16 := by
    rw [ratio,ite_eq_right (show ¬tone ≤ freq by unfold tone; linarith only [freq_pos])]
    unfold tone freq
    norm_num
  apply le_max_of_le_right
  rw [r,max_eq_left (by norm_num)]
  linarith only [h,Harmonic.bounds.1]

theorem cos_left : 0.3238 ≤ cos 1.241 := by
  rw [← sin_pi_div_two_sub]
  have e : 0.3238 ≤ sin 0.329796 :=
    le_trans (by norm_num) (sin_ge_sub_cube (by norm_num))
  exact e.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_gt_d6])
    (by linarith) (by linarith only [pi_gt_d6]))

theorem cos_right : cos 2.82 ≤ -0.9487 := by
  have s : sin 0.1608 ≤ 0.16011 :=
    (sin_upper (by norm_num) (by norm_num)).trans (by norm_num)
  have u : 0.9487 ≤ cos 0.3216 := by
    rw [show (0.3216:ℝ) = 2*0.1608 by norm_num,cos_two_mul_eq_one_sub]
    have p : 0 ≤ sin 0.1608 :=
      sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith only [pi_gt_d6])
    linarith only [pow_le_pow_left₀ p s 2]
  have e : 0.9487 ≤ cos (π - 2.82) :=
    u.trans (cos_le_cos_of_nonneg_of_le_pi (by linarith only [pi_gt_d6])
      (by linarith only [pi_gt_d6]) (by linarith only [pi_lt_d6]))
  rw [cos_pi_sub] at e
  linarith only [e]

def top : Arc := ⟨π/2,π/2⟩

def segment (l u : ℝ) : Arc := ⟨(l+u)/2,(u-l)/2⟩

theorem inside {x l u : ℝ} : (segment l u).Contains x ↔ l ≤ x ∧ x ≤ u := by
  rw [Arc.iff,mem_Icc]
  simp only [Arc.lo,Arc.hi,segment]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

def cuts : Fin 10 → Arc :=
  ![segment 1.241 1.46,
    segment 1.46 1.58,
    segment 1.58 1.74,
    segment 1.74 1.84,
    segment 1.84 1.98,
    segment 1.98 2.12,
    segment 2.12 2.3,
    segment 2.3 2.42,
    segment 2.4 2.56,
    segment 2.55 2.82]

theorem cover {x : ℝ} (h0 : 1.241 ≤ x) (hi : x ≤ 2.82) :
    ∃ i : Fin 10, (cuts i).Fits x := by
  rcases le_total x 1.46 with up|h1
  · exact ⟨0,Arc.fits (inside.mpr ⟨h0,up⟩)⟩
  rcases le_total x 1.58 with up|h2
  · exact ⟨1,Arc.fits (inside.mpr ⟨h1,up⟩)⟩
  rcases le_total x 1.74 with up|h3
  · exact ⟨2,Arc.fits (inside.mpr ⟨h2,up⟩)⟩
  rcases le_total x 1.84 with up|h4
  · exact ⟨3,Arc.fits (inside.mpr ⟨h3,up⟩)⟩
  rcases le_total x 1.98 with up|h5
  · exact ⟨4,Arc.fits (inside.mpr ⟨h4,up⟩)⟩
  rcases le_total x 2.12 with up|h6
  · exact ⟨5,Arc.fits (inside.mpr ⟨h5,up⟩)⟩
  rcases le_total x 2.3 with up|h7
  · exact ⟨6,Arc.fits (inside.mpr ⟨h6,up⟩)⟩
  rcases le_total x 2.42 with up|h8
  · exact ⟨7,Arc.fits (inside.mpr ⟨h7,up⟩)⟩
  rcases le_total x 2.56 with up|h9
  · exact ⟨8,Arc.fits (inside.mpr ⟨le_trans (by norm_num : (2.4:ℝ) ≤ 2.42) h8,up⟩)⟩
  exact ⟨9,Arc.fits (inside.mpr ⟨le_trans (by norm_num : (2.55:ℝ) ≤ 2.56) h9,hi⟩)⟩

def bandRow : Fact := Fact.band tone 0.2998 (Harmonic.cap tone)
def realRow : Fact := down (vector tone (-1) 0) (-0.1771)
def tiltedRow : Fact := down (vector tone (-cos 3.1415927) (-sin 3.1415927)) (-0.5194)
def rows : Context := [realRow,tiltedRow]

variable {Γ : Context} {p : Schedule}

def first (u : realRow ∈ Γ) (b : bandRow ∈ Γ) : Projection Γ tone :=
  ⟨-1,0,-0.1771,π,1,0.2998,Harmonic.cap tone,u,b,
    by rw [cos_pi,one_mul],by rw [sin_pi,one_mul],one_pos⟩

def second (u : tiltedRow ∈ Γ) (b : bandRow ∈ Γ) : Projection Γ tone :=
  ⟨-cos 3.1415927,-sin 3.1415927,-0.5194,3.1415927-π,1,0.2998,Harmonic.cap tone,u,b,
    by rw [cos_sub_pi,one_mul],by rw [sin_sub_pi,one_mul],one_pos⟩

theorem modulus : 0.5475 ≤ √(0.2998:ℝ) := le_sqrt_of_sq_le (by norm_num)

theorem first_cut {u : realRow ∈ Γ} {b : bandRow ∈ Γ} {x : ℝ}
    (a : top.Contains x) (e : (first u b).Allowed x) : (segment 1.241 π).Contains x := by
  rw [Arc.Contains,top,abs_le] at a
  have nz : ¬ 0 < (first u b).z := by norm_num [first]
  rw [Projection.Allowed,Projection.scale,ite_eq_right nz] at e
  simp only [first,one_mul,cos_sub_pi,mul_neg] at e
  refine inside.mpr ⟨?_,by linarith only [a.2]⟩
  by_contra! h
  have c := cos_left.trans (cos_le_cos_of_nonneg_of_le_pi
    (by linarith only [a.1]) (by linarith only [pi_gt_d6]) h.le)
  linarith only [e,mul_le_mul modulus c (by norm_num) (sqrt_nonneg _)]

theorem second_cut {u : tiltedRow ∈ Γ} {b : bandRow ∈ Γ} {x : ℝ}
    (a : (segment 1.241 π).Contains x) (e : (second u b).Allowed x) : x ≤ 2.82 := by
  have nz : ¬ 0 < (second u b).z := by norm_num [second]
  rw [Projection.Allowed,Projection.scale,ite_eq_right nz] at e
  simp only [second,one_mul] at e
  by_contra! h
  have c := (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (inside.mp a).2 h.le).trans cos_right
  have d : |(x-(3.1415927-π))-x| ≤ 0.000001 :=
    abs_le.mpr ⟨by linarith only [pi_gt_d6],by linarith only [pi_lt_d6]⟩
  have f : 0.948699 ≤ -cos (x-(3.1415927-π)) := by
    linarith only [c,le_of_abs_le ((abs_cos_sub_cos_le _ _).trans d)]
  have k := mul_le_mul modulus f (by norm_num) (sqrt_nonneg _)
  rw [mul_neg] at k
  linarith only [e,k]

def Children (p : Schedule) : Prop :=
  ∀ i : Fin 10, Derives p [(cuts i).atom tone] [[leftHalf]]

theorem split_root (root : top.atom tone ∈ Γ) (b : bandRow ∈ Γ)
    (u : realRow ∈ Γ) (v : tiltedRow ∈ Γ) (children : Children p) :
    Derives p Γ [[leftHalf]] := by
  refine .project (first u b) top (fun _ : Fin 1 ↦ segment 1.241 π) root
    (fun _ a e ↦ ⟨0,Arc.fits (first_cut a e)⟩) ?_
  intro _
  refine .project (second (List.mem_cons_of_mem _ v) (List.mem_cons_of_mem _ b))
    (segment 1.241 π) cuts List.mem_cons_self
    (fun _ a e ↦ cover (inside.mp a).1 (second_cut a e)) ?_
  intro i
  exact .forget (fun a h ↦ by rw [List.mem_singleton.mp h]; exact List.mem_cons_self) (children i)

theorem orient (useTone : tone ∈ p.freqs) (cert : Derives p [] [rows]) (children : Children p) :
    Derives p [Fact.arc (9*freq/4) (π/2) (π/2)] [[leftHalf]] := by
  change Derives p [top.atom tone] [[leftHalf]]
  refine .join (middle := [rows]) (.forget (by simp) cert) ?_
  intro Δ e
  rw [List.mem_singleton.mp e]
  refine .add (a := bandRow) (.initial useTone tone_pos tone_base le_rfl) ?_
  exact split_root (by simp [rows]) List.mem_cons_self (by simp [rows]) (by simp [rows]) children

end Ruler170.Branches.Trees.RootArc

namespace Erdos170
open Filter Ruler170 Ruler170.Exact Ruler170.PolynomialTrial Ruler170.Wirtinger.Trace
open Ruler170.Branches Ruler170.Branches.Trees Ruler170.Branches.Trees.RootArc
open scoped Topology

theorem erdos170.root_value {p q : Schedule} (useTone : tone ∈ p.freqs)
    (cert : Derives p [] [rows]) (children : Children p)
    (loc : Derives q [leftHalf] requested) {B : Source} (g : Affine.PositiveProgram B) :
    erdos170.answer = Short.answer ∧
    Tendsto (fun N => F N / √N) atTop (𝓝 Short.answer) ∧
    ∀ n : ℕ, |(Short.value n : ℝ) - erdos170.answer| < (1/2:ℝ)^n :=
  erdos170.turn_value (orient useTone cert children) loc g

end Erdos170

open Ruler170.Branches.Trees.RootArc
#check @tone_base
#check @cos_left
#check @cos_right
#check @cover
#check @first_cut
#check @second_cut
#check @orient
#check @Erdos170.erdos170.root_value
#print axioms tone_base
#print axioms cos_left
#print axioms cos_right
#print axioms cover
#print axioms first_cut
#print axioms second_cut
#print axioms orient
#print axioms Erdos170.erdos170.root_value
