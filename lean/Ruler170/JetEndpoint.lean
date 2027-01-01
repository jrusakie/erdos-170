module

public import Ruler170.JetNormalize

/-!
# Physical coordinates at the beginning and end of each run
-/

@[expose] public section
open MeasureTheory Set Filter
namespace Ruler170.Jets
open Ruler170.Enclose Ruler170.Exact.Short

noncomputable section

def point (r : Bool) (x : ℝ) := if r then 1-x else x

def index (r front : Bool) (u : Panel) : ℕ :=
  if r then B-(if front then u.r else u.l) else if front then u.l else u.r

def offset (r front : Bool) : ℤ := if r = front then 1 else -1
def speed (r : Bool) : ℤ := if r then -(2*(B:ℤ)) else 2*B
def lengthZ (u : Panel) : ℤ := (u.r:ℤ)-u.l

def terms (f : Data) (u : Panel) (r front : Bool) :=
  quant (speed r) (lengthZ u) (translate (offset r front) (scaled u.z)) 0 S f.denom

theorem length_pos {u : Panel} (a : u.valid = true) : (0:ℝ) < lengthZ u := by
  rw [lengthZ,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact sub_pos.mpr (by exact_mod_cast Enclose.valid u a)

theorem index_arg {u : Panel} (h : u.valid = true) (b : u.r ≤ B)
    (r front : Bool) (x : ℝ) :
    arg u (point r x) = offset r front + ((speed r:ℝ)/lengthZ u)*(x-edge (index r front u)) := by
  have P := base_pos
  have k := (Enclose.valid u h).le.trans b
  have W : 0 < (u.r:ℝ)-u.l := sub_pos.mpr (by exact_mod_cast Enclose.valid u h)
  cases r <;> cases front <;>
    simp only [point,index,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,offset,
      speed,edge,Nat.cast_sub b,Nat.cast_sub k,lengthZ,Int.cast_sub,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_one,Int.cast_neg,Int.cast_mul,arg] <;> field_simp <;> ring

theorem add_len (p q : List ℤ) :
    (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons c p ih =>
    cases q with
    | nil => simp [add]
    | cons a t => simp [add,ih,max_add_add_right]

theorem translate_len (s : ℤ) (p : List ℤ) : (translate s p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c t ih =>
    simp only [translate,comb,add_len,mul,List.length_map,List.length_cons,ih,List.length_nil]
    omega

theorem scaled_len (u : Panel) (a : u.valid = true) :
    (scaled u.z).length ≤ 28 := by
  have e := (of_decide_eq_true a).2
  unfold scaled
  split
  · decide
  · next a s h => simpa [h] using e

end

end Ruler170.Jets
#print axioms Ruler170.Jets.index_arg
