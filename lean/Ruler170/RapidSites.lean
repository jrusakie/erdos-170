module

public import Ruler170.RapidLatticeCount
public import Ruler170.RapidKnots
public import Ruler170.ExactOrders

/-! A lattice fixed before choosing the precision or the intermediate rational endpoint. -/

@[expose] public section
namespace Ruler170.Rapid.Construct.Footprint
open Exact PolynomialTrial Exact.Elimination Stationary.Mesh

structure Frame (h : Curve) (J B : ℕ) : Prop where
  positive : 0 < J
  multiple : 400 ∣ J
  size : J ≤ B
  large : 5 ≤ B
  seed : ∀ s, Fits s J B h
  anchor : ∀ s, Site s J B bRef

def fixedSize (J : ℕ) : Curve → ℕ
  | [] => 0
  | c::f => max (max (scaled J c.cut.x).natAbs (span c.p+2)) (fixedSize J f)

theorem rational_site {J B : ℕ} {a : ℚ} (h : a.den ∣ J)
    (b : (scaled J a).natAbs ≤ B) (s : ℚ) : Site s J B a := by
  refine ⟨scaled J a,0,b,Nat.zero_le _,?_⟩
  apply Rat.cast_injective (α := ℝ)
  simp only [Int.cast_zero,zero_mul,add_zero,Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast]
  exact (scaled_val h).symm

def fixedKnots : Curve → List ℚ
  | [] => []
  | c::f => c.cut.x :: fixedKnots f

theorem fixed_fits {J B : ℕ} (h : Curve) (d : ∀ a ∈ fixedKnots h, a.den ∣ J)
    (b : fixedSize J h ≤ B) (s : ℚ) : Fits s J B h := by
  induction h with
  | nil => exact Fits.nil
  | cons c f ih =>
    rw [fixedKnots,List.forall_mem_cons] at d
    rw [fixedSize,max_le_iff,max_le_iff] at b
    exact Fits.cons.mpr ⟨⟨rational_site d.1 b.1.1 s,b.1.2⟩,ih d.2 b.2⟩

theorem fixed_frame (h : Curve) : ∃ J B, Frame h J B := by
  let l := bRef :: fixedKnots h
  let J := 400 * denominator l
  let B := max (max 5 J) (max (fixedSize J h) (scaled J bRef).natAbs)
  have a : ∀ x ∈ l, x.den ∣ J :=
    fun x hx ↦ (denominator_spec l x hx).trans (dvd_mul_left _ _)
  have L : (5 ≤ B ∧ J ≤ B) ∧ fixedSize J h ≤ B ∧ (scaled J bRef).natAbs ≤ B := by
    unfold B
    omega
  rw [show l = bRef :: fixedKnots h from rfl,List.forall_mem_cons] at a
  exact ⟨J,B,Nat.mul_pos (by decide) (denominator_pos l),dvd_mul_right _ _,
    L.1.2,L.1.1,fixed_fits h a.2 L.2.1,rational_site a.1 L.2.2⟩

namespace Frame
variable {h : Curve} {J B k : ℕ} (T : Frame h J B)
include T

theorem first (s : ℚ) : Site s J B s :=
  ⟨0,J,Nat.zero_le _,by simpa using T.size,by simp⟩

theorem last (s : ℚ) : Site s J B 1 :=
  ⟨J,0,by simpa using T.size,Nat.zero_le _,by simp⟩

theorem division (s : ℚ) (i : ℕ) (u : i ≤ 400) :
    Site s J B (s + i * Moving.width s) := by
  obtain ⟨D,e⟩ := T.multiple
  have P : 400 * D ≤ B := e ▸ T.size
  refine ⟨(i*D:ℕ),((400-i)*D:ℕ),?_,?_,?_⟩
  · simpa only [Int.natAbs_natCast] using (Nat.mul_le_mul_right D u).trans P
  · simpa only [Int.natAbs_natCast] using
      (Nat.mul_le_mul_right D (Nat.sub_le 400 i)).trans P
  rw [e,Moving.width]
  push_cast [Nat.cast_sub u]
  ring

theorem stairs (s : ℚ) (w : Values) : Fits s J B (Moving.stairs s w) := by
  rw [Moving.stairs,tabulate_eq]
  apply Fits.collect
  intro i
  have L := T.division s i.val i.isLt.le
  have R : Site s J B (Moving.start s i + Moving.width s) := by
    have H := T.division s (i.val+1) i.isLt
    rw [Moving.start,show s + i.val * Moving.width s + Moving.width s =
      s + ((i.val+1:ℕ):ℚ)*Moving.width s by push_cast; ring]
    exact H
  rw [Moving.block,Exact.segment,Fits.cons,Fits.cons]
  have U : 3 ≤ B := le_trans (by decide) T.large
  exact ⟨⟨L,U⟩,⟨R,by simpa only [span_neg,span_scalar] using U⟩,Fits.nil⟩

theorem action (s : ℚ) (f : Curve) (M : Exact.Mat) : Fits s J B (Moving.action s f M) := by
  rw [Moving.action,tabulate_eq]
  exact T.stairs _ _

theorem response (s : ℚ) (f : Curve) (S : Exact.System) : Fits s J B (Moving.response s f S) := by
  rw [Moving.response,tabulate_eq,tabulate_eq]
  exact T.stairs _ _

theorem base (s : ℚ) : Fits s J B (Moving.base s h) :=
  (((T.seed s).after (c:=⟨bRef,true⟩) (T.anchor s)).strip (T.first s) (T.last s)).pack

theorem invert {s : ℚ} {f : Curve} (S : Exact.System)
    (p : Fits s J k f) (b : B ≤ k) : Fits s J k (Moving.invert s S f) := by
  have u := p.append (((T.response s f S).mono b).scale (-1))
  exact ((u.scale aRef⁻¹).strip ((T.first s).mono b) ((T.last s).mono b)).pack

theorem direction (s : ℚ) (S : Exact.System) : Fits s J B (Moving.direction s S h) :=
  T.invert _ ((T.base s).scale _) le_rfl

end Frame
end Ruler170.Rapid.Construct.Footprint
#print axioms Ruler170.Rapid.Construct.Footprint.fixed_frame
#print axioms Ruler170.Rapid.Construct.Footprint.Frame.invert
