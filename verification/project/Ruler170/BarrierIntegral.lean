module

public import Ruler170.BarrierTape

/-!
# From a signed check to the integral over a single part

The pointwise comparison is only used on the open physical interval.
This permits distinct traces of the two polynomial rows at the knots.
-/

@[expose] public section
open Real MeasureTheory Set
open scoped Interval
noncomputable section

namespace Ruler170.Barrier
open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Stationary

def point (u : Panel) (i : ℤ) : ℝ :=
  (coord i*(length u:ℝ)+((u.l:ℝ)+u.r))/(2*(B:ℝ))

theorem point_left (u : Panel) : point u (-unit) = edge u.l := by
  have P := unit_pos
  have K := base_pos
  simp only [point,coord,length,Int.cast_sub,Int.cast_natCast,Int.cast_neg,edge]
  field_simp
  ring

theorem point_right (u : Panel) : point u unit = edge u.r := by
  have P := unit_pos
  have K := base_pos
  simp only [point,coord,length,Int.cast_sub,Int.cast_natCast,edge]
  field_simp
  ring

theorem point_mono {u : Panel} (v : u.valid = true) : Monotone (point u) :=
  fun _ _ e ↦ div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right (coord_le.mpr e) (length_pos v).le) _)
    (mul_nonneg (by norm_num) base_pos.le)

theorem arg_point {u : Panel} (v : u.valid = true) (i : ℤ) : arg u (point u i) = coord i := by
  have d := length_pos v
  have b := base_pos
  rw [arg,point,← Int.cast_natCast u.r,← Int.cast_natCast u.l]
  have k : ((u.r:ℤ):ℝ)-((u.l:ℤ):ℝ) = length u := by rw [length,Int.cast_sub]
  rw [k]
  field_simp
  ring

theorem arg_mono {u : Panel} (v : u.valid = true) : Monotone (arg u) :=
  fun _ _ e ↦ div_le_div_of_nonneg_right
    (sub_le_sub_right (mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num) base_pos.le)) _)
    (sub_nonneg.mpr (by exact_mod_cast (valid u v).le))

theorem arg_D (u : Panel) (x : ℝ) : HasDerivAt (arg u) (rate u) x := by
  simpa only [arg,rate,length,Int.cast_sub,Int.cast_natCast,mul_one] using!
    ((((hasDerivAt_id' x).const_mul (2*(B:ℝ))).sub_const ((u.l:ℝ)+u.r)).div_const
      ((u.r:ℝ)-u.l))

def factor (b x : ℝ) := exp (4*(x-b))
def price (b x : ℝ) (c : ℤ) := factor b x * ((c:ℝ)/scale)
def primitive (b : ℝ) (u : Panel) (q : List ℤ) (x : ℝ) :=
  factor b x * (eval q (arg u x)/scale)

theorem primitive_D (b : ℝ) (u : Panel) (q : List ℤ) (x : ℝ) :
    HasDerivAt (primitive b u q) (factor b x * bill u q (arg u x)) x := by
  have E := (((hasDerivAt_id' x).sub_const b).const_mul 4).exp
  have Q := ((eval_D q (arg u x)).comp x (arg_D u x)).div_const (scale:ℝ)
  convert E.mul Q using 1
  · rfl
  simp only [factor,bill,Function.comp_apply]
  ring

theorem rate_cont (b : ℝ) (u : Panel) (q : List ℤ) :
    Continuous (fun x ↦ factor b x * bill u q (arg u x)) := by
  have C : Continuous (arg u) := continuous_iff_continuousAt.mpr fun x ↦ (arg_D u x).continuousAt
  have F : Continuous (factor b) := by unfold factor; fun_prop
  exact F.mul (((continuous_const.mul ((eval_cont _).comp C)).add
    (continuous_const.mul ((eval_cont _).comp C))).div_const _)

theorem region {u : Panel} (m : u ∈ forward.rows) : hull u ⊆ Icc b₀ 1 := by
  obtain ⟨l,_,r⟩ := Chain.inside (Data.ok forward_ok) m
  rw [← knot_eq,← edge_end]
  exact Icc_subset_Icc (edge_le.mpr l) (edge_le.mpr r)

def major (r : ℤ) (t : ℝ) :=
  let X := forward.val t + ratio r*slope.val t
  max (0.055*(X^2 + 1e-12)) (0.055*((1/0.621922-X)^2 + 1e-12))

structure Controlled (b : ℝ) (r : ℤ) (f : ℝ → ℝ) : Prop where
  integrable : IntegrableOn f (Icc b₀ 1)
  bound : ∀ t ∈ Icc b₀ 1, f t ≤ factor b t * major r t

variable {b : ℝ} {r : ℤ} {f : ℝ → ℝ} (H : Controlled b r f)

include H in
theorem Controlled.integral {u v : Panel} (m : u ∈ forward.rows) (n : v ∈ slope.rows)
    (l : u.l = v.l) (a : u.r = v.r) {i j c : ℤ}
    (hi : -unit ≤ i) (e : i ≤ j) (hj : j ≤ unit) {q : List ℤ}
    (hc : c ≤ (trace q i).l) (ok : checks u v r i j q = true) :
    (∫ t in point u i..point u j, f t) ≤
      price b (point u j) (trace q j).r - price b (point u i) c := by
  have v0 := (Chain.inside (Data.ok forward_ok) m).2.1
  have L : edge u.l ≤ point u i := (point_left u).symm.le.trans (point_mono v0 hi)
  have R : point u j ≤ edge u.r := (point_mono v0 hj).trans_eq (point_right u)
  have E := point_mono v0 e
  have sub : Ioo (point u i) (point u j) ⊆ Icc b₀ 1 :=
    fun t ht ↦ region m ⟨L.trans ht.1.le,ht.2.le.trans R⟩
  have T := rate_cont b u q
  have P := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive b u q)
    (fun x _ ↦ primitive_D b u q x) (T.intervalIntegrable (point u i) (point u j))
  calc
    _ ≤ ∫ t in point u i..point u j, factor b t * bill u q (arg u t) := by
      rw [intervalIntegral.integral_of_le E,intervalIntegral.integral_of_le E,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      apply setIntegral_mono_on (H.integrable.mono_set sub)
        (T.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
      intro t ht
      have g : t ∈ domain u := by
        unfold domain
        split
        · exact ⟨L.trans ht.1.le,ht.2.le.trans R⟩
        exact ⟨L.trans ht.1.le,ht.2.trans_le R⟩
      have z : arg u t ∈ Icc (coord i) (coord j) := by
        rw [← arg_point v0 i,← arg_point v0 j]
        exact ⟨arg_mono v0 ht.1.le,arg_mono v0 ht.2.le⟩
      obtain ⟨A,C⟩ := checks_ok v0 m n l a ok g z
      exact (H.bound t (sub ht)).trans
        (mul_le_mul_of_nonneg_left (max_le A C) (exp_pos _).le)
    _ = _ := P
    _ ≤ _ := by
      unfold price primitive
      rw [arg_point v0 j,arg_point v0 i]
      exact sub_le_sub
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (trace_ok q j).2 scale_pos.le)
          (exp_pos _).le)
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((show (c:ℝ) ≤ ((trace q i).l:ℝ) by exact_mod_cast hc).trans (trace_ok q i).1)
          scale_pos.le) (exp_pos _).le)

end Ruler170.Barrier
open Ruler170.Barrier
#check @Controlled.integral
#print axioms primitive_D
#print axioms Controlled.integral
