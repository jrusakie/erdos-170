module

public import Ruler170.Realization

/-!
# Resolving the two arguments of a correlation

An even test vanishing at zero can be assigned entirely to the larger
point of each pair. The diagonal is allowed to have positive mass.
-/

@[expose] public section
open MeasureTheory Measure Filter Set
noncomputable section

namespace Ruler170.Borel

def fixed (a : ℝ) : Test := ⟨fun _ ↦ a,Good.const _⟩
def right (x : X) (f : Test) := slice x (rev f)
def both (x : X) (f : Test) := slice x f + right x f

theorem read_add (f g : Test) (x : X) :
    read (f+g) x = read f x + read g x := x.val.map_add _ _

theorem read_sub (f g : Test) (x : X) :
    read (f-g) x = read f x - read g x := _root_.map_sub x.val f g

theorem read_smul (c : ℝ) (f : Test) (x : X) :
    read (c • f) x = c * read f x := x.val.map_smul c f

theorem read_fixed (c : ℝ) (x : X) :
    read (fixed c) x = c * total x := by
  have E : fixed c = c • fixed 1 := by
    apply Subtype.ext
    funext t
    exact (mul_one c).symm
  rw [E,read_smul]
  rfl

theorem read_left (x : X) (f : Test) (y : X) : read (slice x f) y = read f (corr y x) := rfl
theorem read_right (x : X) (f : Test) (y : X) :
    read (right x f) y = read f (corr x y) := (exchange x y f).symm

theorem read_both (x : X) (f : Test) (y : X) :
    read (both x f) y = read f (corr x y + corr y x) := by
  rw [both,read_add,read_left,read_right,(read f).map_add,add_comm]

def rising (f : Test) : Test := by
  refine ⟨(Ioi 0).indicator f.val, (good f).meas.indicator measurableSet_Ioi,?_⟩
  obtain ⟨C,c⟩ := (good f).bdd
  refine ⟨C, fun t ↦ ?_⟩
  by_cases ht : 0 < t
  · rw [indicator_of_mem ht]
    exact c t
  rw [indicator_of_notMem ht,abs_zero]
  exact (abs_nonneg _).trans (c 0)

theorem branches {f : Test} (e : ∀ t, f.val (-t) = f.val t) (z : f.val 0 = 0) :
    rising f + rev (rising f) = f := by
  apply Subtype.ext
  funext t
  change (Ioi 0).indicator f.val t + (Ioi 0).indicator f.val (-t) = f.val t
  rcases lt_trichotomy t 0 with l|rfl|l
  · rw [indicator_of_notMem (not_lt.mpr l.le),indicator_of_mem (neg_pos.mpr l),e,zero_add]
  · simp [z]
  · rw [indicator_of_mem l,indicator_of_notMem (not_lt.mpr (neg_nonpos.mpr l.le)),add_zero]

theorem half_diagonal {f : Test} (e : ∀ t, f.val (-t) = f.val t) (z : f.val 0 = 0) (x : X) :
    read (right x (rising f)) x = read f (corr x x) / 2 := by
  have h := congrArg (fun q ↦ read q (corr x x)) (branches e z)
  change read (rising f + rev (rising f)) (corr x x) = read f (corr x x) at h
  rw [read_add,← exchange x x (rising f)] at h
  rw [read_right]
  linarith only [h]

namespace Smoothed
variable {s : Setting} (u : Smoothed s)

def rq := u.W - right (lift (Ruler170.Dual.kernel s.μ)) u.W
def rr := fixed 1 - right s.F u.W
def rp := right s.P u.W
def rd := right s.R u.W

theorem read_rq (x : X) : read u.rq x = u.terms.q x := by
  rw [rq,read_sub,read_right]
  rfl

theorem read_rr (x : X) : read u.rr x = u.terms.r x := by
  rw [rr,read_sub,read_fixed,one_mul,read_right]
  rfl

theorem read_rp (x : X) : read u.rp x = u.terms.N s.P x := read_right _ _ _
theorem read_rd (x : X) : read u.rd x = u.terms.N s.R x := read_right _ _ _

theorem half_G :
    read (right s.G (rising u.W)) s.G = u.terms.N s.G s.G / 2 :=
  half_diagonal u.even (u.zero 0 ⟨by norm_num,by norm_num⟩) _

end Smoothed
end Ruler170.Borel
#print axioms Ruler170.Borel.Smoothed.half_G
