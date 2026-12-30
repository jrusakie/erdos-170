module

public import Ruler170.LawSite

/-! Los dos puntos de salto dejan ventanas disjuntas después del filtrado. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace Law
open Wide.Kink


theorem power_disjoint {F G : Signals} (h : Shares.Valid F) (e : Shares.Valid G)
    (n : ∀ i x, F i x = 0 ∨ G i x = 0) :
    Shares.power (F+G) = Shares.power F + Shares.power G := by
  unfold Shares.power
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold Spectral.weight
  rw [← integral_add (h i).regular.second (e i).regular.second]
  apply integral_congr_ae
  filter_upwards with x
  change (F i x+G i x)^2 = F i x ^ 2 + G i x ^ 2
  rcases n i x with l|l <;> rw [l] <;> ring

variable {k : Tilt} (p : Profiles k)

theorem reversed (e : p.Even) (f : Test) (i : Fin 2) :
    (p.N i).apply (rev f).val = Wide.turn ((p.N i).apply f.val) := by
  have E : mirrorAt 0 f = rev f := by
    apply Subtype.ext
    funext x
    rw [mirrorAt_apply,zero_sub]
    rfl
  funext x
  simpa only [E,zero_sub,Wide.turn] using p.reflect_factor e i 0 x f

theorem reverse_power (e : p.Even) (f : Test) :
    Shares.power (products p.N (rev f).val) = Shares.power (products p.N f.val) := by
  unfold Shares.power
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [products,products,reversed p e,Wide.turn_weight]

def joint (b a h j : ℝ) (f : Test) :=
  site p b b a h f + site p b 1 0 j (rev f)

theorem joint_bound (e : p.Even) {b : ℝ} (hb : b ≤ 0.1602) (a h j : ℝ) (f : Test)
    (m : ∀ i, Local ((p.N i).apply f.val)) :
    Shares.power (joint p b a h j f) ≤ (fee b b a h + fee b 1 0 j) *
      Shares.power (products p.N f.val) := by
  have mr : ∀ i, Local ((p.N i).apply (rev f).val) := fun i ↦ by
    rw [reversed p e]
    exact (m i).turn
  rw [joint,power_disjoint (site_valid p b b a h f) (site_valid p b 1 0 j (rev f)) ?_,
    add_mul]
  · have R := site_bound p b 1 0 j (rev f) mr
    rw [reverse_power p e] at R
    exact add_le_add (site_bound p b b a h f m) R
  intro i x
  rcases le_or_gt 0.105 |x-b| with l|l
  · exact Or.inl (site_off p b b a h f i (m i) l)
  exact Or.inr (site_off p b 1 0 j (rev f) i (mr i)
    (by linarith only [hb,(abs_lt.mp l).2,neg_le_abs (x-1)]))

def jumps (u : Front) :=
  joint p u.b (u.adjusted.val u.b) (u.shape.val u.b) (u.shape.val 1) (impulse u)

def jumpBill (u : Front) :=
  fee u.b u.b (u.adjusted.val u.b) (u.shape.val u.b) + fee u.b 1 0 (u.shape.val 1)

theorem jump_power {u : Front} {A : Axes} {Z : Test} (d : Domain (exactSource A Z) u)
    (e : p.Even) (β : ℝ) :
    Shares.power (jumps p (atBeta u β)) ≤ jumpBill (atBeta u β) * gain p u :=
  joint_bound p e (begin_bound d).2 _ _ _ (impulse u)
    (filtered_odd p e (impulse_signal d) (impulse_odd d) fun _ hx ↦ off d hx)

end Law

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @Law.power_disjoint
#check @Law.reverse_power
#check @Law.joint_bound
#check @Law.jump_power
#print axioms Law.power_disjoint
#print axioms Law.reverse_power
#print axioms Law.joint_bound
#print axioms Law.jump_power
