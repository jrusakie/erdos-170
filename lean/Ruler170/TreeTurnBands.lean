module

public import Ruler170.TreeTurnAngles

/-!
# Six squared modulus bands and their exact rational roots

The endpoints proposed in report 3-2 are checked against the analytic
base and cap. The lower bound uses the increasing dependence on leech.
-/

@[expose] public section
open Real Set

namespace Ruler170.Branches.Trees.Turn
open Harmonic CosInt Ruler170.Branches.Trees.Even

def band (k : ℕ) : ℕ × ℕ :=
  match k with
  | 9 => (5476,5582)
  | 12 => (7303,7445)
  | 15 => (5443,5735)
  | 16 => (5606,5928)
  | 18 => (6978,7306)
  | 20 => (5816,6293)
  | _ => (1,1)

def chords : List ℕ := [9,12,15,16,18,20]

structure Slice where
  k : ℕ
  l : ℕ
  h : ℕ
  deriving DecidableEq

def Slice.valid (s : Slice) : Bool :=
  decide (s.k ∈ chords ∧ s.l ≤ s.h ∧ s.h ≤ 6284 ∧ s.h-s.l ≤ 3100)

def boxCheck (k : ℕ) (C U : ℤ) := decide
  (2*(Fden:ℤ)*(C*sineF k + |C| * (2*(tol:ℤ))) ≤ U*(k*Fnum:ℕ)*S)

noncomputable section

def low (k : ℕ) : ℝ := ((band k).1:ℝ)/10000
def high (k : ℕ) : ℝ := ((band k).2:ℝ)/10000

theorem low_nn (k : ℕ) : 0 ≤ low k := by unfold low; positivity

theorem high_pos (k : ℕ) : 0 < high k := by
  have P : 0 < (band k).2 := by unfold band; split <;> decide
  unfold high
  positivity

def InBand (k : ℕ) :=
  2 ≤ k ∧ k ≤ 40 ∧ low k ^ 2 ≤ Harmonic.base (angle k) ∧ Harmonic.cap (angle k) ≤ high k ^ 2

theorem band_check (k : ℕ) (u v : ℤ) (a : 4 < k) (b : k ≤ 40)
    (l : boxCheck k (-10^8) (-u) = true) (h : boxCheck k (10^8) v = true)
    (f : low k ^ 2 ≤ (u:ℝ)/10^8 + 2.434467256422 - 2 -
      (((k:ℝ)/4)^2-1)*(2.43677664-2.434467256422))
    (g : (v:ℝ)/10^8 + 0.43677664 ≤ high k ^ 2) : InBand k := by
  have a' : 2 ≤ k := by omega
  have x := box_upper a' b (C := -10^8) (U := -u) (of_decide_eq_true l)
  have y := box_upper a' b (C := 10^8) (U := v) (of_decide_eq_true h)
  push_cast at x y
  have e : (4:ℝ) < k := by exact_mod_cast a
  have p := freq_pos
  have r : ratio (angle k) = ((k:ℝ)/4)^2 := by
    rw [ratio,ite_eq_right (show ¬angle k ≤ freq by
      unfold angle; linarith only [mul_lt_mul_of_pos_right e p])]
    unfold angle
    field_simp
  have z : 0 ≤ ((k:ℝ)/4)^2 - 1 := by nlinarith only [e]
  refine ⟨a',b,?_,?_⟩
  · apply le_max_of_le_right
    rw [r,max_eq_left z]
    linarith only [x,f,Harmonic.bounds.1,mul_le_mul_of_nonneg_left Harmonic.bounds.1.le z]
  unfold Harmonic.cap
  linarith only [y,g]

theorem bands {k : ℕ} (e : k ∈ chords) : InBand k := by
  simp only [chords,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · apply band_check 9 (-12521602) (-12521597) <;> first | decide +kernel | norm_num [low,high,band]
  · apply band_check 12 11748545 11748550 <;> first | decide +kernel | norm_num [low,high,band]
  · apply band_check 15 (-10796268) (-10796263) <;> first | decide +kernel | norm_num [low,high,band]
  · apply band_check 16 (-8547317) (-8547312) <;> first | decide +kernel | norm_num [low,high,band]
  · apply band_check 18 9693846 9693851 <;> first | decide +kernel | norm_num [low,high,band]
  · apply band_check 20 (-4078309) (-4078304) <;> first | decide +kernel | norm_num [low,high,band]

namespace Slice

def arc (s : Slice) : Arc := ⟨((s.l+s.h:ℕ):ℝ)/2000,((s.h-s.l:ℕ):ℝ)/2000⟩
def atom (s : Slice) : Fact := s.arc.atom (angle s.k)
def belt (s : Slice) : Fact := Fact.band (angle s.k) (low s.k ^ 2) (high s.k ^ 2)

theorem contains {s : Slice} (e : s.l ≤ s.h) {x : ℝ} :
    s.arc.Contains x ↔ (s.l:ℝ)/1000 ≤ x ∧ x ≤ (s.h:ℝ)/1000 := by
  rw [Arc.iff,mem_Icc,Arc.lo,Arc.hi,arc]
  simp only [Nat.cast_add,Nat.cast_sub e]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith only [h,k]

theorem initial {p : Schedule} (h : Supply p) {s : Slice} (e : s.valid = true) (Γ : Context) :
    Step p Γ s.belt := by
  have w : s.k ∈ chords := (of_decide_eq_true e).1
  obtain ⟨l,u,i,j⟩ := bands w
  exact .initial (h.1 s.k l u) (angle_pos l) i j

theorem direction {p : Schedule} (h : Supply p) {s : Slice} (e : s.valid = true)
    {Γ : Context} (x : s.atom ∈ Γ) (y : s.belt ∈ Γ) :
    Direction p Γ (angle s.k) (low s.k ^ 2) (high s.k ^ 2) s.arc.center s.arc.radius := by
  obtain ⟨k,_,_,d⟩ := of_decide_eq_true e
  obtain ⟨l,u,_⟩ := bands k
  refine ⟨h.1 s.k l u,sq_nonneg _,pow_pos (high_pos _) _,y,x,?_⟩
  change ((s.h-s.l:ℕ):ℝ)/2000 ≤ π/2
  have t : ((s.h-s.l:ℕ):ℝ) ≤ 3100 := by exact_mod_cast d
  linarith only [t,pi_gt_d20]

end Slice
end
end Ruler170.Branches.Trees.Turn
open Ruler170.Branches.Trees.Turn
#print axioms bands
#print axioms Slice.contains
#print axioms Slice.initial
#print axioms Slice.direction
