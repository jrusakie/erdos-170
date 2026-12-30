module

public import Ruler170.GramPulseCells
public import Ruler170.TapOrbit

/-! Recintos de escala fija para las muestras de la forma de Toeplitz. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

def base : ℤ := 10^26

theorem base_pos : 0 < (base : ℝ) := by norm_num [base]

structure Ball where
  mid : ℤ
  rad : ℤ

def Enc (a : Ball) (x : ℝ) : Prop := |(a.mid:ℝ) - base*x| ≤ a.rad

def exactInt (k : ℤ) : Ball := ⟨base*k,0⟩
def times (k : ℤ) (a : Ball) : Ball := ⟨k*a.mid,|k| * a.rad⟩

instance : Add Ball := ⟨fun a b ↦ ⟨a.mid+b.mid,a.rad+b.rad⟩⟩
instance : Sub Ball := ⟨fun a b ↦ ⟨a.mid-b.mid,a.rad+b.rad⟩⟩
instance : Neg Ball := ⟨fun a ↦ ⟨-a.mid,a.rad⟩⟩

/-- Centro redondeado hacia abajo. Se cobra otra unidad para redondear el radio. -/
def ratio (m r d : ℤ) : Ball := ⟨m/d,r/d+2⟩
def frac (m d : ℤ) : Ball := ratio (base*m) 0 d

instance : Mul Ball :=
  ⟨fun a b ↦ ratio (a.mid*b.mid)
    (a.rad*b.rad + a.rad*|b.mid| + |a.mid| * b.rad) base⟩

variable {a b : Ball} {x y : ℝ}

theorem exact_ok (k : ℤ) : Enc (exactInt k) k := by simp [Enc,exactInt]

theorem Enc.nonneg (h : Enc a x) : (0:ℝ) ≤ a.rad := (abs_nonneg _).trans h

theorem Enc.times (h : Enc a x) (k : ℤ) : Enc (Tau.times k a) (k*x) := by
  simp only [Enc,Tau.times,Int.cast_mul,Int.cast_abs]
  rw [mul_left_comm (base:ℝ),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem Enc.add (h : Enc a x) (g : Enc b y) : Enc (a+b) (x+y) := by
  change |((a.mid+b.mid:ℤ):ℝ)-base*(x+y)| ≤ ((a.rad+b.rad:ℤ):ℝ)
  rw [Int.cast_add,Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add h g)

theorem Enc.sub (h : Enc a x) (g : Enc b y) : Enc (a-b) (x-y) := by
  change |((a.mid-b.mid:ℤ):ℝ)-base*(x-y)| ≤ ((a.rad+b.rad:ℤ):ℝ)
  rw [Int.cast_sub,Int.cast_add,mul_sub,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add h g)

theorem Enc.neg (h : Enc a x) : Enc (-a) (-x) := by
  change |((-a.mid:ℤ):ℝ)-base*(-x)| ≤ (a.rad:ℝ)
  rwa [Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]

theorem ratio_ok {m r d : ℤ} (p : (0:ℝ) < d)
    (z : |(m:ℝ) - d*(base*x)| ≤ r) : Enc (ratio m r d) x := by
  have E : |(m:ℝ)/d - base*x| ≤ (r:ℝ)/d := by
    apply (le_div_iff₀ p).mpr
    rw [← abs_of_pos p,← abs_mul,abs_of_pos p,sub_mul,div_mul_cancel₀ _ p.ne',
      mul_comm _ (d:ℝ)]
    exact z
  have U := (abs_le.mp (Jets.floor_cost r d p)).1
  have H := (abs_sub_le ((m/d:ℤ):ℝ) ((m:ℝ)/d) (base*x)).trans
    (add_le_add (Jets.floor_cost m d p) E)
  simp only [Enc,ratio,Int.cast_add,Int.cast_ofNat]
  linarith only [H,U]

theorem frac_ok (m d : ℤ) (p : 0 < d) : Enc (frac m d) ((m:ℝ)/d) := by
  have h : (0:ℝ) < d := by exact_mod_cast p
  apply ratio_ok h
  rw [Int.cast_mul,mul_left_comm (d:ℝ),mul_div_cancel₀ _ h.ne',sub_self,abs_zero,Int.cast_zero]

theorem Enc.mul (h : Enc a x) (g : Enc b y) : Enc (a*b) (x*y) := by
  unfold Enc at h g
  apply ratio_ok base_pos
  push_cast
  let u := (a.mid:ℝ) - base*x
  let v := (b.mid:ℝ) - base*y
  rw [show (a.mid:ℝ)*b.mid - base*(base*(x*y)) =
    -(u*v)+u*b.mid+a.mid*v by unfold u v; ring]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_neg,abs_mul,abs_mul,abs_mul]
  exact add_le_add (add_le_add
    (mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h))
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))) (mul_le_mul_of_nonneg_left g (abs_nonneg _))

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @Enc.mul
#check @ratio_ok
#check @frac_ok
#print axioms Enc.mul
#print axioms ratio_ok
#print axioms frac_ok
