module

public import Ruler170.Cells
public import Ruler170.Centre

/-!
# A uniform mesh and its perturbation at the free endpoint
-/

@[expose] public section
open MeasureTheory Set
noncomputable section

namespace Ruler170.Stationary.Mesh

abbrev Idx := Fin 400

def dx (s : ℝ) : ℝ := (1-s)/400
def left (s : ℝ) (i : Idx) : ℝ := s + (i.val:ℝ)*dx s
def node (i : Idx) : ℝ := left b₀ i + dx b₀/2
def cell (s : ℝ) (i : Idx) : Set ℝ :=
  if i.val = 399 then Icc (left s i) (left s i + dx s)
  else Ico (left s i) (left s i + dx s)

def which (s t : ℝ) : Idx :=
  if t = 1 then ⟨399,by decide⟩
  else ⟨min 399 ⌊(t-s)/dx s⌋₊,by omega⟩

variable {s : ℝ}

theorem width (hs : s ∈ axis) : 0 < dx s ∧ dx s ≤ 0.0021 := by
  obtain ⟨ha,hb⟩ := axis_bounds hs
  unfold dx
  constructor <;> linarith

theorem limits (hs : s ∈ axis) (i : Idx) :
    s ≤ left s i ∧ left s i + dx s ≤ 1 := by
  have hp := (width hs).1
  have hi : (i.val:ℝ) ≤ 399 := by exact_mod_cast (show i.val ≤ 399 by omega)
  unfold left
  exact ⟨le_add_of_nonneg_right (by positivity),by
    linarith only [mul_le_mul_of_nonneg_right hi hp.le,show 400 * dx s = 1-s by unfold dx; ring]⟩

theorem across (hs : s ∈ axis) (i : Idx) (t : ℝ) :
    t ∈ cell s i ↔ t ∈ Icc s 1 ∧ which s t = i := by
  have hp := (width hs).1
  obtain ⟨hl,hu⟩ := limits hs i
  have last (e : i.val = 399) : left s i + dx s = 1 := by
    unfold left dx
    rw [e]
    norm_num
    ring
  by_cases ht : t = 1
  · subst t
    have H : s ≤ 1 := hl.trans ((le_add_of_nonneg_right hp.le).trans hu)
    simp only [cell,which,Fin.ext_iff,mem_Icc,le_refl,and_true,true_and,H]
    by_cases h : i.val = 399
    · simp [h,last h,show left s i ≤ 1 by linarith]
    · simp [h,mem_Ico,not_lt.mpr hu,Ne.symm h]
  have small (h : t ∈ Icc s 1) : which s t = i ↔
      left s i ≤ t ∧ t < left s i + dx s := by
    have nn := div_nonneg (sub_nonneg.mpr h.1) hp.le
    have hx : ⌊(t-s)/dx s⌋₊ < 400 := by
      rw [Nat.floor_lt nn,div_lt_iff₀ hp]
      norm_num
      unfold dx
      linarith only [lt_of_le_of_ne h.2 ht]
    simp only [which,ht,↓reduceIte,Fin.ext_iff]
    change min 399 ⌊(t-s)/dx s⌋₊ = i.val ↔ _
    rw [min_eq_right (by omega),Nat.floor_eq_iff nn,le_div_iff₀ hp,div_lt_iff₀ hp]
    unfold left
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith only [u,v]
  have part : t ∈ cell s i ↔ left s i ≤ t ∧ t < left s i + dx s := by
    unfold cell
    split
    · rename_i h
      rw [mem_Icc,last h]
      exact and_congr_right fun _ ↦ ⟨fun p ↦ lt_of_le_of_ne p ht,le_of_lt⟩
    · rfl
  rw [part]
  constructor
  · intro p
    have h : t ∈ Icc s 1 := ⟨hl.trans p.1,p.2.le.trans hu⟩
    exact ⟨h,(small h).mpr p⟩
  · exact fun h ↦ (small h.1).mp h.2

def grid (hs : s ∈ axis) : Cells s (dx s) Idx where
  part := cell s
  index := which s
  length := (width hs).1
  bSet i := by unfold cell; split; exact measurableSet_Icc; exact measurableSet_Ico
  member := across hs
  width i := by
    have hp := (width hs).1
    unfold cell
    split
    · rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hp.le)]
      ring
    · rw [Real.volume_real_Ico, max_eq_left (by linarith : 0 ≤ left s i + dx s - left s i)]
      ring

theorem close {t d : ℝ} {i : Idx} (hs : s ∈ axis) (hsd : |s-b₀| ≤ d)
    (ht : t ∈ (grid hs).part i) : |t-node i| ≤ dx b₀/2+d := by
  have hi : (i.val:ℝ) ≤ 399 := by exact_mod_cast (show i.val ≤ 399 by omega)
  have nn : (0:ℝ) ≤ i.val := by positivity
  obtain ⟨L,U⟩ := abs_le.mp hsd
  have dp := (abs_nonneg _).trans hsd
  change t ∈ cell s i at ht
  have e : left s i ≤ t ∧ t ≤ left s i + dx s := by
    unfold cell at ht
    split at ht
    · exact ht
    · exact ⟨ht.1,ht.2.le⟩
  have p := mul_le_mul_of_nonneg_left L (show 0 ≤ 400-(i.val:ℝ) by linarith)
  have q := mul_le_mul_of_nonneg_left U (show 0 ≤ 399-(i.val:ℝ) by linarith)
  unfold node left dx at *
  apply abs_le.mpr
  constructor
  · linarith only [e.1,p,mul_nonneg nn dp]
  · linarith only [e.2,q,mul_nonneg (show 0 ≤ 1+(i.val:ℝ) by positivity) dp]

end Ruler170.Stationary.Mesh
#print axioms Ruler170.Stationary.Mesh.close
