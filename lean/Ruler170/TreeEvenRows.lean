module

public import Ruler170.TreeInterpolation

/-!
# Realizing even rows of the orientation tree

Weights and the signed coefficients of the disks are integers in
one common scale. Bids are used only for the subsequent lower bound.
-/

@[expose] public section
open Real Set
noncomputable section

namespace Ruler170.Branches.Trees.Even
open Ruler170.Borel Harmonic

def W : ℕ := 10^14

theorem Wpos : (0:ℝ) < W := by unfold W; positivity

def angle (k : ℕ) : ℝ := k*freq/4
def cut (k : ℕ) : ℝ := k/40

def Supply (p : Schedule) : Prop :=
  (∀ k : ℕ, 2 ≤ k → k ≤ 40 → angle k ∈ p.freqs) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ 28 → cut k ∈ p.ends)

def chart : Schedule :=
  ⟨(Finset.Icc 2 40).image angle,(Finset.Icc 1 28).image cut,∅,∅⟩

theorem supplied : Supply chart := by
  constructor
  · intro k a b
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem angle (Finset.mem_Icc.mpr ⟨a,b⟩))
  exact fun k a b ↦ Finset.mem_image_of_mem cut (Finset.mem_Icc.mpr ⟨a,b⟩)

theorem Supply.tone {p : Schedule} (h : Supply p) : RootArc.tone ∈ p.freqs := by
  simpa only [angle,RootArc.tone,Nat.cast_ofNat] using h.1 9 (by decide) (by decide)

structure Disk where
  k : ℕ
  weight : ℕ
  coeff : ℤ
  bid : ℤ

structure Port where
  k : ℕ
  weight : ℕ
  bid : ℕ

structure Book where
  mass : ℕ
  disks : List Disk
  ports : List Port

def Disk.Valid (d : Disk) : Prop := 2 ≤ d.k ∧ d.k ≤ 40 ∧ 0 < d.weight
def Port.Valid (e : Port) : Prop := 1 ≤ e.k ∧ e.k ≤ 28

def Book.Valid (A : Book) : Prop :=
  (∀ d ∈ A.disks, d.Valid) ∧ (∀ e ∈ A.ports, e.Valid)

def Disk.price (d : Disk) : ℝ :=
  -(d.weight:ℝ) * box (angle d.k) - (d.coeff:ℝ)^2 / d.weight

def Disk.term (d : Disk) (x : ℝ) : ℝ :=
  2 * (d.coeff:ℝ) * cos (angle d.k * (x-1/2))

def Disk.wave (d : Disk) (x : ℝ) : ℝ := d.weight * cos (angle d.k * x)

def Port.price (e : Port) : ℝ := e.weight * √(cut e.k)

def Port.term (e : Port) (x : ℝ) : ℝ :=
  (e.weight:ℝ)/2 * ((left (cut e.k)).val x + (right (cut e.k)).val x)

namespace Book

def price (A : Book) : ℝ :=
  (A.mass:ℝ)*(2+1.56027794204*1.5610178219) +
    (A.disks.map Disk.price).sum + (A.ports.map Port.price).sum

def signal (A : Book) (x : ℝ) : ℝ :=
  -(A.mass:ℝ)*(1.56027794204+1.5610178219) + (A.disks.map (fun d ↦ d.term x)).sum

def windows (A : Book) (x : ℝ) : ℝ := (A.ports.map (fun e ↦ e.term x)).sum

def other (A : Book) (x : ℝ) : ℝ :=
  (A.mass:ℝ) - (A.disks.map (fun d ↦ d.wave x)).sum

def floor₂ (A : Book) : ℤ := (A.mass:ℤ) - (A.disks.map Disk.weight).sum

theorem other_zero (A : Book) : A.other 0 = A.floor₂ := by
  unfold other floor₂
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  congr 1
  induction A.disks with
  | nil => simp
  | cons d ds ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      Nat.cast_add,ih]; simp [Disk.wave]

theorem other_min (A : Book) (x : ℝ) : (A.floor₂:ℝ) ≤ A.other x := by
  rw [← other_zero]
  unfold other
  apply sub_le_sub_left
  induction A.disks with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    apply add_le_add _ ih
    simp only [Disk.wave,mul_zero,cos_zero,mul_one]
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)

variable {p : Schedule} {Γ : Context}

def Realizes (A : Book) (a : Rows p Γ) : Prop :=
  (W:ℝ)*a.rhs = A.price ∧
  (∀ f x, (W:ℝ)*a.diff₁ f x = (W:ℝ)*f.val x + A.signal x - A.windows x) ∧
  (∀ x, (W:ℝ)*a.diff₂ 0 x = A.other x)

private theorem realize_mass (m : ℕ) : ∃ a : Rows p Γ, Realizes ⟨m,[],[]⟩ a := by
  have hw := Wpos
  refine ⟨(Rows.empty p Γ).prepend .mass ((m:ℝ)/W) (by positivity),?_,?_,?_⟩
  · rw [Rows.prepend_rhs]
    simp only [price,List.map_nil,List.sum_nil,add_zero]
    have h : (Rows.empty p Γ).rhs = 0 := by
      unfold Rows.rhs
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
    rw [h,add_zero]
    field_simp
  · intro f x
    rw [Rows.prepend_left]
    have h : (Rows.empty p Γ).diff₁ f x = f.val x := by
      unfold Rows.diff₁
      apply Eq.trans _ (sub_zero (f.val x))
      apply congrArg (fun y : ℝ ↦ f.val x - y)
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
    rw [h]
    simp only [signal,windows,List.map_nil,List.sum_nil,add_zero,sub_zero]
    change (W:ℝ)*(f.val x - m / (W:ℝ)*((1.56027794204+1.5610178219)*1)) = _
    field_simp
    ring
  intro x
  rw [Rows.prepend_right]
  have h : (Rows.empty p Γ).diff₂ 0 x = 0 := by
    unfold Rows.diff₂
    apply Eq.trans _ (sub_zero (0:ℝ))
    apply congrArg (fun y : ℝ ↦ 0 - y)
    exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
  rw [h]
  simp only [other,List.map_nil,List.sum_nil,sub_zero]
  change (W:ℝ)*(0 - m / (W:ℝ)*(-1)) = _
  field_simp
  ring

private theorem realize_disks (s : Supply p) (m : ℕ) (ds : List Disk)
    (v : ∀ d ∈ ds, d.Valid) : ∃ a : Rows p Γ, Realizes ⟨m,ds,[]⟩ a := by
  induction ds with
  | nil => exact realize_mass m
  | cons d ds ih =>
    obtain ⟨a,ha,hf,hg⟩ := ih (fun b h ↦ v b (List.mem_cons_of_mem _ h))
    obtain ⟨lo,hi,h⟩ := v d List.mem_cons_self
    have hw := Wpos
    have hd : 0 < (d.weight:ℝ) := by exact_mod_cast h
    let z := -(d.coeff:ℝ) / d.weight
    refine ⟨a.prepend (.disk (s.1 d.k lo hi) z 0) ((d.weight:ℝ)/W)
      (by positivity),?_,?_,?_⟩
    · rw [Rows.prepend_rhs,mul_add,ha]
      simp only [price,List.map_cons,List.sum_cons,Disk.price,z]
      field_simp
      ring
    · intro f x
      rw [Rows.prepend_left,mul_sub,hf]
      change _ - (W:ℝ)*(d.weight / (W:ℝ) *
        (2*(z*cos (angle d.k*(x-1/2)) + 0*sin (angle d.k*(x-1/2))))) = _
      simp only [signal,windows,List.map_cons,List.sum_cons,z,zero_mul,add_zero]
      rw [Disk.term]
      field_simp
      ring
    intro x
    rw [Rows.prepend_right,mul_sub,hg]
    change _ - (W:ℝ)*(d.weight / (W:ℝ)*cos (angle d.k*x)) = _
    simp only [other,List.map_cons,List.sum_cons]
    rw [Disk.wave]
    field_simp
    ring

theorem realize (A : Book) (s : Supply p) (v : A.Valid) :
    ∃ a : Rows p Γ, A.Realizes a := by
  obtain ⟨m,ds,es⟩ := A
  obtain ⟨vd,ve⟩ := v
  change ∀ d ∈ ds, d.Valid at vd
  change ∀ e ∈ es, e.Valid at ve
  induction es with
  | nil => exact realize_disks s m ds vd
  | cons e es ih =>
    obtain ⟨a,ha,hf,hg⟩ := ih (fun b h ↦ ve b (List.mem_cons_of_mem _ h))
    obtain ⟨lo,hi⟩ := ve e List.mem_cons_self
    have hw := Wpos
    have hl : 0 < cut e.k := by unfold cut; have : 0 < e.k := lo; positivity
    have hu : cut e.k ≤ 1 := by
      unfold cut
      have : (e.k:ℝ) ≤ 28 := by exact_mod_cast hi
      linarith
    have he : 2*√((1/2:ℝ)*(1/2)*cut e.k) = √(cut e.k) := by
      symm
      rw [sqrt_eq_iff_eq_sq hl.le (by positivity),mul_pow,sq_sqrt (by positivity)]
      ring
    refine ⟨a.prepend (.ends (s.2 e.k lo hi) hl hu (u := 1/2) (v := 1/2)
      (by norm_num) (by norm_num)) ((e.weight:ℝ)/W) (by positivity),?_,?_,?_⟩
    · rw [Rows.prepend_rhs,mul_add,ha,he]
      simp only [price,List.map_cons,List.sum_cons,Port.price]
      field_simp
      ring
    · intro f x
      rw [Rows.prepend_left,mul_sub,hf]
      change _ - (W:ℝ)*(e.weight / (W:ℝ) *
        (1/2*(left (cut e.k)).val x + 1/2*(right (cut e.k)).val x)) = _
      simp only [windows,List.map_cons,List.sum_cons,Port.term,signal]
      field_simp
      ring
    intro x
    rw [Rows.prepend_right,mul_sub,hg]
    change _ - (W:ℝ)*(e.weight / (W:ℝ)*0) = _
    simp only [mul_zero,sub_zero,other]

end Book
end Ruler170.Branches.Trees.Even

open Ruler170.Branches.Trees.Even
#check @Book.realize
#check @Book.other_min
#print axioms supplied
#print axioms Book.realize
#print axioms Book.other_zero
#print axioms Book.other_min
