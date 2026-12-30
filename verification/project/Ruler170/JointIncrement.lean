module

public import Ruler170.JointJumps

/-! Aplicación de los tres recorridos a las filas y columnas del núcleo. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology

namespace Ruler170.Wirtinger.Trace.Panels
open Ruler170.Forms Ruler170.Borel Ruler170.Spectral Ruler170.Stationary
open Ruler170.Enclose Ruler170.Exact.Short
noncomputable section


open Passage IntegerAxes

theorem crosses_append (js ks : List Jump) (a b y : ℝ) :
    crosses (js++ks) a b y = crosses js a b y + crosses ks a b y := by
  simp only [crosses,List.map_append,List.sum_append]

theorem column_int (A : Array2) (a b y : ℝ) : IntegrableOn (fun x ↦ A.val x y) (Ioc a b) := by
  obtain ⟨C,c⟩ := A.bound
  have H : Borel.Good (fun x ↦ A.val x y) :=
    ⟨A.meas.comp (measurable_id.prodMk measurable_const),C,fun x ↦ c x y⟩
  exact H.integrable _

theorem add_change (U V : Array2) (a b y : ℝ) :
    change (U.add V) a b y = change U a b y + change V a b y :=
  integral_add (column_int U a b y) (column_int V a b y)

theorem scale_change (U : Array2) (t a b y : ℝ) :
    change (U.scale t) a b y = t * change U a b y := integral_const_mul _ _

def offsetLag (x y : ℝ) := base * Passage.plus.coeff x y

theorem offset_increment {a b : ℝ} (h : a ≤ b) (y : ℝ) :
    (∫ x in Ioc a b, base * Passage.plus.rateW x y) = offsetLag b y - offsetLag a y := by
  apply smooth_integral (by simp only [Passage.rateW]; fun_prop) _ h
  exact fun t ↦ (Passage.plus.coeff_D t y).const_mul base

def colLag (T : Table) (x y : ℝ) := offsetLag x y +
  Passage.plus.original T.den T.rows y x + Passage.minus.original T.den T.rows y x

def rowJumps (T : Table) := Passage.plus.jumps T ++ Passage.minus.jumps T

variable {T : Table} {j k u : ℝ} {o : ℕ} {a b y : ℝ}

theorem Table.abs_input (c : chain knot T.rows = true) (t : ℝ) :
    T.val |t| = T.val t + T.val (-t) := by
  rcases le_total 0 t with l|l
  · have H : -t ∉ Icc b₀ 1 := fun e ↦ by linarith only [Pair.pos,l,e.1]
    rw [abs_of_nonneg l,(Table.off c H).1,add_zero]
  have H : t ∉ Icc b₀ 1 := fun e ↦ by linarith only [Pair.pos,l,e.1]
  rw [abs_of_nonpos l,(Table.off c H).1,zero_add]

theorem lag_row {r : ℤ} (c : chain knot (phi r).rows = true) (x y : ℝ) :
    (plan chosenTable).row (r/10000) x y = colLag (phi r) x y := by
  rw [Plan.row,phi_eq,Table.abs_input c,neg_sub]
  simp only [colLag,offsetLag,Passage.original,Passage.input,Passage.coeff,
    Table.val,base,add_mul,add_assoc]

theorem line_column (r : ℤ) (x y : ℝ) : (plan chosenTable).column (r/10000) x y =
    Passage.total.original (eta r).den (eta r).rows y x := by
  rw [Plan.column,line_eq]; rfl

theorem Table.Checked.lag_change (c : T.Checked base j k o u)
    (p : a ∈ mesh) (q : b ∈ mesh) (s : y ∈ mesh) (h : a ≤ b) :
    change c.lag a b y =
      (offsetLag b y - offsetLag a y) +
      (∫ x in Ioc a b, Passage.plus.density T.den T.rows y x) +
      (∫ x in Ioc a b, Passage.minus.density T.den T.rows y x) := by
  have H : IntegrableOn (fun x ↦ base * Passage.plus.rateW x y) (Ioc a b) := by
    have V : Continuous (fun x ↦ base * Passage.plus.rateW x y) := by
      simp only [Passage.rateW]
      fun_prop
    exact V.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have P := Passage.plus.density_int T.den T.rows y a b
  have M := Passage.minus.density_int T.den T.rows y a b
  have HP : IntegrableOn (fun x ↦ base * Passage.plus.rateW x y +
    Passage.plus.density T.den T.rows y x) (Ioc a b) := H.add P
  rw [← offset_increment h,← integral_add H P,← integral_add HP M,change]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x t
  dsimp only
  rw [c.lag_val (mesh_mid p q t) s]
  simp only [gradientPhi,Table.val,Table.der,neg_sub,density,Passage.input,speed,Passage.coeff,rateW]
  ring

theorem Table.Checked.lag_increment (c : T.Checked base j k o u)
    (p : a ∈ mesh) (q : b ∈ mesh) (h : a ≤ b) :
    ∀ᵐ y ∂volume.restrict mesh, colLag T b y - colLag T a y =
      change c.lag a b y + crosses (rowJumps T) a b y := by
  filter_upwards [passage_change Passage.plus T c.ok p q h, passage_change Passage.minus T c.ok p q h,
    ae_restrict_mem (show MeasurableSet mesh from measurableSet_Icc)] with y P M s
  rw [rowJumps,crosses_append,c.lag_change p q s h,colLag,colLag]
  linarith only [P,M]

theorem Table.Checked.anti_increment (c : T.Checked 0 j k o u)
    (p : a ∈ mesh) (q : b ∈ mesh) (h : a ≤ b) :
    ∀ᵐ y ∂volume.restrict mesh, total.original T.den T.rows y b - total.original T.den T.rows y a =
      change c.anti a b y + crosses (total.jumps T) a b y := by
  filter_upwards [passage_change total T c.ok p q h,
    ae_restrict_mem (show MeasurableSet mesh from measurableSet_Icc)] with y E s
  rw [E,change]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x t
  dsimp only
  rw [c.anti_val (mesh_mid p q t) s]
  simp only [density,Passage.input,speed,Passage.coeff,rateW,mul_one,Table.der,Table.val]

end

end Ruler170.Wirtinger.Trace.Panels
open Ruler170.Wirtinger.Trace.Panels
#check @lag_row
#check @Table.Checked.lag_increment
#check @Table.Checked.anti_increment
#print axioms lag_row
#print axioms Table.Checked.lag_increment
#print axioms Table.Checked.anti_increment
