module

public import Ruler170.JetOps

/-!
# Equality to a proposed list of impulses on the whole line
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

structure Track where
  seq : Train
  bits : Tape
  cost : ℤ
  same : tape seq = bits
  norm : weight seq ≤ cost

namespace Track

def start (u : Train) : Track := ⟨u,tape u,weight u,rfl,le_rfl⟩

def plus (u v : Track) : Track :=
  ⟨u.seq ++ v.seq,u.bits ++ v.bits,u.cost + v.cost,by rw [tape_add,u.same,v.same],
   by rw [weight_add]; exact add_le_add u.norm v.norm⟩

def times (u v : Track) : Track :=
  ⟨mix u.seq v.seq,cross u.bits v.bits,u.cost*v.cost,by rw [tape_mix,u.same,v.same],
    (weight_mix _ _).trans (mul_le_mul u.norm v.norm
      (weight_pos v.seq) ((weight_pos u.seq).trans u.norm))⟩

def right (u : Track) (i : ℕ) : Track :=
  ⟨shift i u.seq,slide i u.bits,u.cost,by rw [tape_shift,u.same],
    by rw [weight_shift]; exact u.norm⟩

def cut (u : Track) (i : ℕ) : Track :=
  ⟨crop i u.seq,trim i u.bits,u.cost,by rw [tape_crop,u.same],
    (weight_crop _ _).trans u.norm⟩

def collect (u : Track) : Track :=
  ⟨gather u.seq,fold u.bits,u.cost,by rw [tape_gather,u.same],
    (weight_gather _).trans u.norm⟩

def test (u : Track) (v : Train) :=
  let w := (u.plus (start (scale (-1) v))).collect
  decide (w.cost < radix) && w.bits.all (fun p ↦ p.2 == 0)

theorem agree (u : Track) (v : Train) (h : u.test v = true) (x : ℝ) :
    read u.seq x = read v x := by
  let w := (u.plus (start (scale (-1) v))).collect
  have K : decide (w.cost < radix) = true ∧ w.bits.all (fun p ↦ p.2 == 0) = true :=
    Bool.and_eq_true _ _ |>.mp h
  have Z := zero_all (w.norm.trans_lt (of_decide_eq_true K.1)) (w.same.symm ▸ K.2) x
  change read (gather (u.seq ++ scale (-1) v)) x = 0 at Z
  rw [read_gather,read_add,read_scale,Int.cast_neg,Int.cast_one,neg_one_mul] at Z
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

end Track

end

end Ruler170.Jets
#print axioms Ruler170.Jets.Track.agree
