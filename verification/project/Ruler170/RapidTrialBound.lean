module

public import Ruler170.RapidOrderBound
public import Ruler170.RapidEmit

/-!
# Number of knots, order, subdivision budget and number of integers

The second iteration is linear in its previous iterate. Hence its order
grows by the order of the fixed primal at each step. The final bound
counts integers, without assigning unit cost to arithmetic on them.
-/

@[expose] public section
namespace Ruler170.Rapid.Construct
open Exact PolynomialTrial
namespace Footprint
namespace Frame
variable {h : Curve} {J B P : ℕ} (T : Frame h J B)
include T

theorem secondary {s : ℚ} {u : Item} (g : Fits s J P u.f) (b : B ≤ P) (j : ℕ) :
    Fits s J (P*(j+1)) (iterateQ dualSystem s u j) := by
  induction j with
  | zero => exact Fits.nil
  | succ j ih =>
    rw [iterateQ,Nat.mul_succ]
    have b' := b.trans (Nat.le_add_left P (P*(j+1)))
    have q := ih.mono (Nat.le_add_right (P*(j+1)) P)
    have r := (ih.flip.cross g).append (ih.cross g)
    apply T.invert _ _ b'
    unfold loadQ
    apply Fits.pack
    exact (((q.scale _).append ((T.action _ _ _).mono b')).append
      (r.scale _)).append ((T.single _ _).mono b')

theorem two (s : ℚ) (S : Exact.System) (k j : ℕ) :
    let u := Moving.pair s S h k
    let L := B*(k+8+1)*(j+1)
    Fits s J L u.f ∧ Fits s J L (iterateQ dualSystem s u j) := by
  have g := T.primary s S k
  have b : B ≤ B*(k+8+1) := by rw [Nat.mul_succ]; omega
  exact ⟨g.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)), T.secondary g b j⟩
end Frame

theorem pair_packed (s : ℚ) (S : Exact.System) (h : Curve) (k : ℕ) :
    Packed (Moving.pair s S h k).f := by
  unfold Moving.pair
  exact packed_pack _

theorem iteration_packed (s : ℚ) (u : Item) (j : ℕ) : Packed (iterateQ dualSystem s u j) := by
  cases j with
  | zero => exact List.nodup_nil
  | succ j => rw [iterateQ,Moving.invert]; exact packed_pack _

theorem order_size (n B : ℕ) :
    B*(precision n+8+1)*(rounds (precision n)+1) ≤ B*23*19*(n+1)^2 := by
  have a : precision n+8+1 ≤ 23*(n+1) := by unfold precision; omega
  have b : rounds (precision n)+1 ≤ 19*(n+1) := by unfold rounds precision; omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left B a) b).trans_eq (by ring)

theorem rows_size (m M : ℕ) (f : Curve) (r : List ℤ) (p : degreeBound f ≤ m) :
    (emitRows (sheet m M f) r).length ≤ (m+2)*f.length + r.length := by
  induction f with
  | nil => simp [sheet,emitRows]
  | cons c f ih =>
    rw [degreeBound,max_le_iff] at p
    have H := ih p.2
    rw [sheet,List.length_cons,Nat.mul_succ]
    split
    · rw [emitRows,List.length_cons,List.length_cons,List.length_append,List.length_map]
      omega
    exact H.trans (by omega)

theorem stream_size (T : TrialData) :
    T.tape.length ≤ 8 + (T.order+2)*(T.g.length+T.q.length) := by
  have q := rows_size T.order T.den T.q [] T.degrees.2.2
  have g := rows_size T.order T.den T.g (emitSheet (sheet T.order T.den T.q) [])
    T.degrees.2.1
  simp only [TrialData.tape,emitSheet,List.length_cons,List.length_nil,Nat.mul_add] at q g ⊢
  omega

theorem division_size (m : ℕ) : 2^depth m ≤ 64*(2*m+1)^2 := by
  rw [depth,pow_succ]
  have h := Nat.pow_log_le_self 2 (show 32*(2*m+1)^2 ≠ 0 by positivity)
  exact (Nat.mul_le_mul_right 2 h).trans_eq (by ring)

theorem total_size (T : TrialData) {L J : ℕ} (p : 0 < J) (b : 5 ≤ L)
    (f : Fits T.s J L T.g) (v : Fits T.s J L T.q) (fg : Packed T.g) (fq : Packed T.q) :
    T.order ≤ L ∧ T.g.length ≤ capacity L ∧ T.q.length ≤ capacity L ∧
    2^depth T.order ≤ 64*(2*L+1)^2 ∧
    T.tape.length ≤ 8 + (L+2)*(capacity L+capacity L) := by
  have m : T.order ≤ L := max_le b (max_le f.degree v.degree)
  have a := f.count p fg
  have d := v.count p fq
  refine ⟨m,a,d,(division_size T.order).trans ?_,(stream_size T).trans ?_⟩
  · gcongr
  exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right m 2) (Nat.add_le_add a d)) 8

theorem Frame.total {h : Curve} {J B : ℕ} (H : Frame h J B)
    (s : ℚ) (S : Exact.System) (k j L : ℕ) (bb : B*(k+8+1)*(j+1) ≤ L) :
    let u := Moving.pair s S h k
    let T : TrialData := ⟨s,u.x,u.f,iterateQ dualSystem s u j⟩
    T.order ≤ L ∧ T.g.length ≤ capacity L ∧ T.q.length ≤ capacity L ∧
    2^depth T.order ≤ 64*(2*L+1)^2 ∧
    T.tape.length ≤ 8 + (L+2)*(capacity L+capacity L) := by
  intro u T
  have b := H.large.trans ((Nat.le_mul_of_pos_right B (Nat.succ_pos (k+8))).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans bb))
  obtain ⟨g,q⟩ := H.two s S k j
  exact total_size T H.positive b (g.mono bb) (q.mono bb)
    (pair_packed s S h k) (iteration_packed s u j)

end Footprint
open Footprint

theorem data_size : ∃ C : ℕ, ∀ n : ℕ,
    let L := C*(n+1)^2
    let T := trials n
    T.order ≤ L ∧ T.g.length ≤ capacity L ∧ T.q.length ≤ capacity L ∧
    2^depth T.order ≤ 64*(2*L+1)^2 ∧
    (tape n).length ≤ 8 + (L+2)*(capacity L+capacity L) := by
  obtain ⟨J,B,H⟩ := fixed_frame Short.seed
  refine ⟨B*23*19,fun n ↦ ?_⟩
  intro L T
  rw [tape,once_eq]
  exact H.total (right (precision n)) system (precision n) (rounds (precision n)) L
    (order_size n B)

end Ruler170.Rapid.Construct
#check @Ruler170.Rapid.Construct.data_size
#print axioms Ruler170.Rapid.Construct.data_size
