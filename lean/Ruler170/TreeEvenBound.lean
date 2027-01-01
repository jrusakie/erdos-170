module

public import Ruler170.TreeEvenRows

/-!
# Reflection and the closed-interval bound for both root rows

Each end window excludes its inner endpoint. A majorant on [a,b]
tests the left window at a and the reflected window at b.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees.Even
open Ruler170.Borel Harmonic RootArc

def sign (turn : Bool) : ℤ := if turn then 1 else -1
def rotation (turn : Bool) : ℕ := if turn then 10^8 else 0
def target (turn : Bool) : Test :=
  if turn then vector tone (-cos 3.1415927) (-sin 3.1415927) else vector tone (-1) 0

def due (turn : Bool) : ℝ := if turn then -0.5194 else -0.1771

theorem target_bound (turn : Bool) (x : ℝ) :
    ((sign turn:ℝ)*W)*cos (tone*(x-1/2)) ≤ (W:ℝ)*(target turn).val x + rotation turn := by
  let y := tone*(x-1/2)
  cases turn with
  | false =>
    change (((-1:ℤ):ℝ)*W)*cos y ≤ (W:ℝ)*(-1*cos y + 0*sin y) + ((0:ℕ):ℝ)
    norm_num
  | true =>
    have h : |(y-3.1415927)-(y-π)| ≤ 0.000001 :=
      abs_le.mpr ⟨by linarith only [pi_gt_d6],by linarith only [pi_lt_d6]⟩
    have e := (abs_le.mp ((abs_cos_sub_cos_le _ _).trans h)).2
    rw [cos_sub_pi,cos_sub] at e
    change (((1:ℤ):ℝ)*W)*cos y ≤
      (W:ℝ)*(-cos 3.1415927*cos y + -sin 3.1415927*sin y) + ((10^8:ℕ):ℝ)
    norm_num [W]
    linarith only [e]

def Port.upper (e : Port) (a b : ℝ) : ℝ :=
  (e.weight:ℝ)/2*((if a < cut e.k then 1 else 0)+(if 1-b < cut e.k then 1 else 0))

theorem Port.upper_eq (e : Port) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    e.upper x x = e.term x := by
  have eq : 1-x < cut e.k ↔ 1-cut e.k < x := by constructor <;> intro <;> linarith
  simp only [upper,term,left,right,window,Set.indicator,mem_Ico,mem_Ioc,hx.1,hx.2,
    true_and,and_true,eq]

theorem Port.upper_mono (e : Port) {x a b : ℝ} (hx : x ∈ Icc a b) :
    e.upper x x ≤ e.upper a b := by
  unfold upper
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · split_ifs <;> norm_num
    linarith [hx.1]
  split_ifs <;> norm_num
  linarith [hx.2]

def Disk.curv (d : Disk) : ℕ := 2*d.coeff.natAbs*d.k^2

theorem angle_sq (k : ℕ) : (angle k)^2 ≤ 81/64 * (k:ℝ)^2 := by
  have h : (freq/4)^2 ≤ 81/64 := by unfold freq; norm_num
  unfold angle
  rw [mul_comm (k:ℝ),mul_div_right_comm,mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem cast_abs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem Disk.bend (d : Disk) : Bend d.term (81/64 * d.curv) := by
  apply (Bend.centered (2*d.coeff) (angle d.k)).mono
  refine (mul_le_mul_of_nonneg_left (angle_sq d.k) (abs_nonneg _)).trans_eq ?_
  unfold curv
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  push_cast
  rw [cast_abs]
  ring

namespace Book

def major (A : Book) (a b : ℝ) := (A.ports.map (fun e ↦ e.upper a b)).sum

def smooth (A : Book) (turn : Bool) (x : ℝ) : ℝ :=
  ((sign turn:ℝ)*W) * cos (tone*(x-1/2)) + A.signal x

theorem major_eq (A : Book) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    A.major x x = A.windows x := by
  unfold major windows
  exact congrArg List.sum (List.map_congr_left (fun e _ ↦ e.upper_eq hx))

theorem major_mono (A : Book) {x a b : ℝ} (hx : x ∈ Icc a b) :
    A.major x x ≤ A.major a b := by
  unfold major
  induction A.ports with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (e.upper_mono hx) ih

theorem major_mirror (A : Book) (x : ℝ) : A.major (1-x) (1-x) = A.major x x := by
  unfold major
  apply congrArg List.sum
  refine List.map_congr_left fun e _ ↦ ?_
  unfold Port.upper
  rw [sub_sub_cancel,add_comm]

theorem smooth_mirror (A : Book) (turn : Bool) (x : ℝ) :
    A.smooth turn (1-x) = A.smooth turn x := by
  have eq (t : ℝ) : cos (t*(1-x-1/2)) = cos (t*(x-1/2)) := by
    rw [show t*(1-x-1/2) = -(t*(x-1/2)) by ring,cos_neg]
  simp only [smooth,signal,Disk.term,eq]

def curv (A : Book) : ℕ := W * 81 + (A.disks.map Disk.curv).sum

theorem bend (A : Book) (turn : Bool) : Bend (A.smooth turn) (81/64 * A.curv) := by
  have h : Bend (fun x ↦ ((sign turn:ℝ)*W)*cos (tone*(x-1/2))) (81/64*((W:ℝ)*81)) := by
    apply (Bend.centered _ _).mono
    have t : tone = angle 9 := by norm_num [RootArc.tone,angle]
    rw [t,abs_mul,abs_of_pos Wpos,show |(sign turn:ℝ)| = 1 by cases turn <;> norm_num [sign],
      one_mul]
    refine (mul_le_mul_of_nonneg_left (angle_sq 9) Wpos.le).trans_eq ?_
    norm_num
    ring
  have g : Bend (fun x ↦ (A.disks.map (fun d ↦ d.term x)).sum)
      (81/64 * ((A.disks.map Disk.curv).sum:ℕ)) := by
    induction A.disks with
    | nil => simpa using Bend.const 0
    | cons d ds ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
      exact d.bend.add ih
  unfold curv
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add]
  exact (h.add ((Bend.const (-(A.mass:ℝ)*(1.56027794204+1.5610178219))).add g)).mono
    (by simp)

def Safe (A : Book) (turn : Bool) (l : ℤ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) (1/2), (l:ℝ)+rotation turn+A.major x x ≤ A.smooth turn x

theorem Safe.full {A : Book} {turn : Bool} {l : ℤ} (h : A.Safe turn l)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (l:ℝ) ≤ (W:ℝ)*(target turn).val x + A.signal x - A.windows x := by
  have e : (l:ℝ)+rotation turn+A.major x x ≤ A.smooth turn x := by
    by_cases q : x ≤ 1/2
    · exact h x ⟨hx.1,q⟩
    rw [← major_mirror,← smooth_mirror]
    exact h (1-x) ⟨sub_nonneg.mpr hx.2,by linarith⟩
  rw [major_eq _ hx,smooth] at e
  linarith only [e,target_bound turn x]

theorem linear {p : Schedule} {Γ : Context} {turn : Bool} {l : ℤ}
    (A : Book) (s : Supply p) (v : A.Valid) (hl : l ≤ 0) (hr : A.floor₂ ≤ 0)
    (price : (W:ℝ)*due turn ≤ A.price + √2.43677664*(l:ℝ) + 0.43677664*A.floor₂)
    (safe : A.Safe turn l) : Linear p Γ (target turn) 0 (due turn) := by
  obtain ⟨a,rhs,hf,hg⟩ := A.realize (Γ := Γ) s v
  have hw := Wpos
  refine Linear.of_bounds (l := (l:ℝ)/W) (r := (A.floor₂:ℝ)/W) a
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hl) hw.le)
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) hw.le) ?_ ?_ ?_
  · apply (mul_le_mul_iff_right₀ hw).mp
    rw [mul_add,mul_add,rhs]
    convert price using 1
    field_simp
  · intro x hx
    rw [div_le_iff₀ hw,mul_comm,hf]
    exact safe.full hx
  intro x _
  rw [div_le_iff₀ hw,mul_comm,hg]
  exact A.other_min x

end Book
end Ruler170.Branches.Trees.Even

open Ruler170.Branches.Trees.Even
#check @Book.linear
#print axioms target_bound
#print axioms Port.upper_mono
#print axioms Book.bend
#print axioms Book.Safe.full
#print axioms Book.linear
