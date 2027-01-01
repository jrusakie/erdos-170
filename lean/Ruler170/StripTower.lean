module

public import Ruler170.StripDraw
public import Ruler170.StripFace

/-! Potencia del término de borde en la coordenada inversa y=(Z/x). -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Real Ruler170.Spectral Ruler170.Affine.Spill.Filtration
open Filter Finset
open scoped Topology
namespace Strip

structure Tower where
  d : ℤ
  a : Code
  b : Code

def tower (Z : ℕ) : List ℤ → Tower
  | [] => ⟨1,C 0,C 0⟩
  | c::p =>
    let w := tower Z p
    ⟨Z*w.d,C (c*w.d)-X*w.b,w.a⟩

def phasor (y A B : ℝ) : ℂ :=
  Complex.I * (y:ℂ) * ((A:ℂ)+Complex.I * (y:ℂ) * B)

theorem phasor_sq (y A B : ℝ) :
    ‖phasor y A B‖^2 = y^2*(A^2+y^2*B^2) := by
  simp only [phasor,norm_mul,Complex.norm_I,one_mul,mul_pow,Complex.norm_real,norm_eq_abs,sq_abs]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  left
  ring

theorem tower_value (p : List ℤ) {Z : ℕ} (h : 0 < (Z:ℝ)) {x : ℝ}
    (y : ℝ) (u : y = Z/x) :
    let w := tower Z p
    0 < (w.d:ℝ) ∧ ∃ A B : ℝ, Rep (y^2) w.a A ∧ Rep (y^2) w.b B ∧
      (w.d:ℂ)*edge (handle x) p = phasor y A B := by
  induction p with
  | nil =>
    refine ⟨by norm_num [tower],0,0,?_,?_,?_⟩
    · simpa only [tower,Int.cast_zero] using rep_C (y^2) 0
    · simpa only [tower,Int.cast_zero] using rep_C (y^2) 0
    simp [edge,phasor]
  | cons c p ih =>
    obtain ⟨P,A,B,F,G,Q⟩ := ih
    refine ⟨?_,((c*(tower Z p).d:ℤ):ℝ)-y^2*B,A,(rep_C _ (c*(tower Z p).d)).minus ((rep_X _).times G),F,?_⟩
    · simp only [tower,Int.cast_mul,Int.cast_natCast]
      exact mul_pos h P
    have H : (Z:ℂ)*handle x = Complex.I*(y:ℂ) := by
      rw [u,handle,Complex.ofReal_div,Complex.ofReal_natCast]
      ring
    simp only [tower,edge,Int.cast_mul,Int.cast_natCast]
    rw [show (Z:ℂ)*(tower Z p).d*(handle x*(c+edge (handle x) p)) =
        ((Z:ℂ)*handle x)*(c*(tower Z p).d+(tower Z p).d*edge (handle x) p) by ring,H,Q]
    unfold phasor
    push_cast
    linear_combination Complex.I * (y:ℂ)^3 * (B:ℂ) * Complex.I_sq

def Tower.energy (w : Tower) := X*(w.a*w.a+X*(w.b*w.b))

theorem tower_energy (p : List ℤ) {Z : ℕ} (h : 0 < (Z:ℝ)) (x : ℝ) :
    let w := tower Z p
    0 < (w.d:ℝ) ∧ Rep ((Z/x:ℝ)^2) w.energy ((w.d:ℝ)^2*‖edge (handle x) p‖^2) := by
  obtain ⟨U,A,B,H,K,L⟩ := tower_value p h (Z/x) rfl
  refine ⟨U,?_⟩
  have E := congrArg (fun z : ℂ ↦ ‖z‖^2) L
  simp only [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,norm_eq_abs,mul_pow,
    sq_abs,phasor_sq] at E
  rw [E,pow_two A,pow_two B]
  exact (rep_X _).times ((H.times H).plus ((rep_X _).times (K.times K)))

end Strip

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.Strip.tower_value
#check @Ruler170.FinitePoly.Strip.tower_energy
#print axioms Ruler170.FinitePoly.Strip.tower_value
#print axioms Ruler170.FinitePoly.Strip.tower_energy
