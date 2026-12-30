module

public import Ruler170.TraceEndpoints

/-!
# A plan on the fixed panels, with a free response table

Only the response table remains to be chosen. The two axes enter as
data. Errors involving the primal and adjoint of the moving problem
are controlled by the verified stationary estimates.
-/

@[expose] public section
open Real MeasureTheory Set
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Borel Ruler170.Enclose Ruler170.Stationary Ruler170.Shares

def referencePlan (A : Axes) (Z : Test) : Plan :=
  let v : Good dual.val := ⟨v_piece.meas,v_piece.bdd⟩
  let f : Good forward.val := by rw [seed_eq]; exact ⟨h_piece.meas,h_piece.bdd⟩
  let p : Good slope.val := ⟨p_piece.meas,p_piece.bdd⟩
  ⟨A,⟨_,((Good.const (1/centre)).sub v).smul (1/0.11)⟩,
      ⟨_,(good Z).smul (1/0.11)⟩,⟨_,f⟩,⟨_,p⟩⟩

theorem reference_diff (A : Axes) (Z : Test) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (referencePlan A Z).diff r t = (1/centre - dual.val t + r * Z.val t)/0.11 := by
  rw [Plan.diff,abs_of_nonneg ht]
  change 1/0.11 * (1/centre - dual.val t) + r * (1/0.11 * Z.val t) = _
  ring

theorem reference_line (A : Axes) (Z : Test) (r t : ℝ) :
    (referencePlan A Z).line r t = forward.val t + r*slope.val t := rfl

theorem axes_self (A : Axes) : Forms.Nearby A A := by
  unfold Forms.Nearby
  simp [Spectral.weight]
  norm_num

structure ResponseTable (Y Z : Test) : Prop where
  size : ∀ t ∈ Icc (0:ℝ) 1, |Z.val t| ≤ 8
  close : ∀ t ∈ Icc (0:ℝ) 1, t ∉ Pair.window b₀ → |Y.val t - Z.val t| ≤ 1e-13

theorem ResponseBounds.unit {b : ℝ} {Y : Test} (u : ResponseBounds b Y)
    {t : ℝ} (ht : t ≤ 1) : |Y.val t| ≤ 7 := by
  rcases lt_or_ge t b with e|e
  · rw [u.left _ e,abs_zero]; norm_num
  exact u.size t ⟨e,ht⟩

theorem ResponseBounds.exact_table {b : ℝ} {Y : Test} (u : ResponseBounds b Y) :
    ResponseTable Y Y :=
  ⟨fun _ ht ↦ (u.unit ht.2).trans (by norm_num),fun _ _ _ ↦ by rw [sub_self,abs_zero]; norm_num⟩

theorem reciprocal_cost {m c : ℝ} (hm : 1 ≤ m) (hc : 1 ≤ c) :
    |1/m - 1/c| ≤ |m-c| := by
  have P := one_le_mul_of_one_le_of_one_le hm hc
  have L := zero_lt_one.trans_le hm
  have U := zero_lt_one.trans_le hc
  have E : 1/m - 1/c = (c-m)/(m*c) := by field_simp
  rw [E,abs_div,abs_of_pos (mul_pos L U),abs_sub_comm]
  exact div_le_self (abs_nonneg _) P

theorem ref_size {m w r y : ℝ} (g : 1 ≤ m) (t : |w| ≤ 1.35)
    (e : |r| ≤ 0.01) (f : |y| ≤ 8) :
    |(1/m-w+r*y)/0.11| ≤ 5000 := by
  have n := zero_lt_one.trans_le g
  have z : 1/m ≤ 1 := div_le_self zero_le_one g
  have l : 0 ≤ 1/m := by positivity
  have s := mul_le_mul e f (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at s
  generalize 1/m = u at z l ⊢
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.11),div_le_iff₀ (by norm_num),abs_le]
  constructor <;> linarith only [l,z,abs_le.mp s,abs_le.mp t]

theorem ref_error {m v w r y z : ℝ} (g : |1/m-1/centre| ≤ 3.07e-43)
    (t : |w-v| ≤ 5.1e-32) (e : |r| ≤ 0.01) (f : |y-z| ≤ 1e-13) :
    |(1/m-w+r*y)/0.11 - (1/centre-v+r*z)/0.11| ≤ 1e-14 := by
  have s := mul_le_mul e f (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at s
  generalize 1/m = u at g ⊢
  generalize 1/centre = c at g ⊢
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.11),div_le_iff₀ (by norm_num),abs_le]
  constructor <;> linarith only [abs_le.mp g,abs_le.mp t,abs_le.mp s]

end Ruler170.Wirtinger.Trace

namespace Ruler170.Stationary.Solution
open Ruler170.Enclose Ruler170.Wirtinger Ruler170.Wirtinger.Trace
open Ruler170.Shares Ruler170.Borel

variable {a b : ℝ} {h w p : ℝ → ℝ} (S : Solution a b h w)

def fixedSource (A : Axes) (Y Z : Test) : Source :=
  ⟨referencePlan A Z,A,S.extension,Y⟩

include S

theorem mass_unit : 1 ≤ mass a h := by
  have H := (abs_le.mp (verified_residuals.narrow.toTables.arc.locate S).2.2.2.2.le).1
  unfold centre at H
  linarith only [H]

theorem mass_reciprocal : |1/mass a h - 1/centre| ≤ 3.07e-43 :=
  (reciprocal_cost S.mass_unit (by norm_num [centre])).trans
    (verified_residuals.narrow.toTables.arc.locate S).2.2.2.2.le

theorem outside_w {t : ℝ} (ht : t ≤ 1) (u : t ∉ Pair.window b₀) :
    |w t - dual.val t| ≤ 5.1e-32 := by
  have N := (verified_residuals.narrow.toTables.arc.locate S).2.2
  rcases le_or_gt b₀ t with e|e
  · have C := S.w_close t ⟨(sub_pos.mp N.1).le.trans e,ht⟩
    rwa [max_eq_right e] at C
  have l : t < b := by
    by_contra! h
    apply u
    unfold Pair.window Pair.ε
    exact ⟨by linarith only [N.2.1,h],by linarith only [e]⟩
  rw [S.2.1.off _ (fun k ↦ l.not_ge k.1),v_piece.off _ (fun k ↦ e.not_ge k.1),
    sub_zero,abs_zero]
  norm_num

theorem fixed_primary {Y : Test} (u : ResponseBounds b Y) (A : Axes) (Z : Test)
    (p : ℝ → ℝ) (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    primary ((S.fixedSource A Y Z).atRecipe a b h p) r t =
      (1 / mass a h - w t + r*Y.val t)/0.11 := by
  change (1/mass a h - (S.extension.val t+S.extension.val (-t))/2 +
    r*(Y.val t+Y.val (-t)))/0.11 = _
  rw [S.extension_even,S.extension_on ht.1 ht.2,
    u.left (-t) (by linarith only [ht.1,S.1.start_pos])]
  ring

theorem fixed_secondary (P : Variation a b h p) (A : Axes) (Y Z : Test)
    {r : ℝ} (e : |r| ≤ 0.01) {t : ℝ} (ht : t ∈ Icc 0.21 2.12) :
    |secondary ((S.fixedSource A Y Z).atRecipe a b h p) r t -
      (referencePlan A Z).line r t| ≤ 1e-14 := by
  rw [reference_line]
  change |(h t + r*p t) - (forward.val t + r*slope.val t)| ≤ _
  rcases le_or_gt t 1 with q|q
  · exact (S.profile_error P e ⟨le_trans (by norm_num [b₀]) ht.1,q⟩).trans (by norm_num)
  have k (x : ℝ) : t ∉ Icc x 1 := fun z ↦ q.not_ge z.2
  rw [S.1.off _ (k _),P.piece.off _ (k _),seed_eq,h_piece.off _ (k _),p_piece.off _ (k _),
    sub_self,abs_zero]
  norm_num

end Ruler170.Stationary.Solution
open Ruler170.Wirtinger.Trace Ruler170.Stationary.Solution
#print axioms axes_self
#print axioms ref_error
#print axioms mass_reciprocal
#print axioms outside_w
#print axioms fixed_primary
#print axioms fixed_secondary
