module

public import Ruler170.RapidSearchGrid

/-!
# A size check before expanding an untrusted offer

The raw header is binary. To bound both the exponent and the number of
subintervals in terms of the number of input integers, prefix the data by
one zero per order. A valid width is positive, so this framing is unique.
-/

@[expose] public section
open Real
namespace Ruler170.Rapid.Construct
open Exact Footprint

def unpad : List ℤ → List ℤ
  | [] => []
  | a::r => if a = 0 then unpad r else a::r

def headerFits (L : ℕ) : List ℤ → Bool
  | _::m::_::_::_::d::_ => decide (0 ≤ m ∧ m.toNat ≤ L ∧ d = (depth m.toNat:ℤ))
  | _ => false

theorem header_bounds {L : ℕ} {a m b s z d : ℤ} {r : List ℤ}
    (h : headerFits L (a::m::b::s::z::d::r) = true) :
    0 ≤ m ∧ m.toNat ≤ L ∧ 0 ≤ d ∧ 2^d.toNat ≤ 64*(2*L+1)^2 := by
  rw [headerFits,decide_eq_true_eq] at h
  obtain ⟨p,q,rfl⟩ := h
  refine ⟨p,q,Int.natCast_nonneg _,?_⟩
  rw [Int.toNat_natCast]
  apply (division_size _).trans
  gcongr

def guarded (n : ℕ) (l : List ℤ) : Option ℚ :=
  let w := unpad l
  if headerFits l.length w then checkTape n w else none

theorem guarded_accept {n : ℕ} {l : List ℤ} {y : ℚ} (h : guarded n l = some y) :
    headerFits l.length (unpad l) = true ∧ checkTape n (unpad l) = some y := by
  unfold guarded at h
  dsimp only at h
  split at h
  · exact ⟨by assumption,h⟩
  contradiction

theorem guarded_sound {n : ℕ} {l : List ℤ} {y : ℚ} (h : guarded n l = some y) :
    |(y:ℝ) - Short.answer| < (1/2:ℝ)^n :=
  check_sound (guarded_accept h).2

def padded (n : ℕ) : List ℤ :=
  let T := once n
  List.replicate T.order (0:ℤ) ++ T.tape

theorem unpad_zeros (k : ℕ) (l : List ℤ) :
    unpad (List.replicate k 0 ++ l) = unpad l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,unpad,ite_eq_left rfl,ih]

theorem unpad_tape (T : TrialData) : unpad T.tape = T.tape := by
  have p : (width T.order T.den:ℤ) ≠ 0 := by exact_mod_cast T.width_ok.ne'
  rw [TrialData.tape]
  rw [unpad,ite_eq_right p]

theorem fits_tape (T : TrialData) : headerFits (T.order + T.tape.length) T.tape = true := by
  rw [TrialData.tape]
  rw [headerFits,decide_eq_true_eq,Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _,Nat.le_add_right _ _,rfl⟩

theorem guarded_complete (n : ℕ) : guarded n (padded n) = some (approximation n) := by
  unfold guarded padded
  dsimp only
  rw [unpad_zeros,unpad_tape,List.length_append,List.length_replicate,fits_tape,ite_eq_left rfl]
  exact check_complete n

theorem padded_size : ∃ C : ℕ, ∀ n : ℕ,
    let L := C*(n+1)^2
    (padded n).length ≤ L + (8 + (L+2)*(capacity L+capacity L)) := by
  obtain ⟨C,H⟩ := data_size
  refine ⟨C,fun n ↦ ?_⟩
  have a : (once n).order ≤ C*(n+1)^2 := by rw [once_eq]; exact (H n).1
  unfold padded
  dsimp only
  rw [List.length_append,List.length_replicate]
  exact Nat.add_le_add a (H n).2.2.2.2

end Ruler170.Rapid.Construct
open Ruler170.Rapid.Construct
#check @header_bounds
#check @guarded_accept
#check @guarded_sound
#check @guarded_complete
#check @padded_size
#print axioms guarded
#print axioms padded
#print axioms header_bounds
#print axioms guarded_accept
#print axioms guarded_sound
#print axioms guarded_complete
#print axioms padded_size
