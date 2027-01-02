module

public import Ruler170.TauSpin

/-! Datos iniciales de la malla, la frecuencia y el corte. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral Ruler170.Borel
open Ruler170.Stationary (b₀)

namespace Tau

def root : Ball := ⟨97467943448089639068384132,1⟩
def small : Ball := ⟨403732584763726991399734,1⟩
def mesh : Ball := ⟨67076904112041893639775,1⟩
def boundary : Ball := ⟨16019716051723549163002298,1⟩
def circle : Ball := ⟨314159265358979323846000000,1000000⟩
def omegaB := solve root small 242
def stepB := omegaB * mesh

theorem root_ok : Enc root (√0.95) := by
  have p : 0.974679434480896390683841319 ≤ √(0.95 : ℝ) :=
    (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have q : √(0.95 : ℝ) ≤ 0.974679434480896390683841321 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  norm_num [Enc,abs_le,root,base] at p q ⊢
  constructor <;> linarith only [p,q]

theorem small_ok : Enc small Band.s₀ := by
  have p : 0.004037325847637269913997343 ≤ √(0.0000163 : ℝ) :=
    (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have q : √(0.0000163 : ℝ) ≤ 0.004037325847637269913997345 :=
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  norm_num [Enc,abs_le,small,base,Band.s₀] at p q ⊢
  constructor <;> linarith only [p,q]

theorem mesh_ok : Enc mesh dx := by norm_num [Enc,mesh,base,dx,b₀]
theorem boundary_ok : Enc boundary b₀ := by norm_num [Enc,boundary,base,b₀]
theorem circle_ok : Enc circle π := by
  norm_num [Enc,abs_le,circle,base]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem omega_ok : Enc omegaB Band.Ω := by
  rw [Band.omega]
  apply root_ok.quot small_ok (by unfold Band.s₀; positivity)
  rw [← Band.omega,abs_of_pos Band.omega_pos,Int.cast_ofNat]
  exact Band.freq_upper

theorem step_ok : Enc stepB Band.stepAngle := omega_ok.mul mesh_ok

def rootTurn := turn root 1

theorem rootTurn_ok : Rot rootTurn (√0.95) := by
  simpa only [rootTurn,Nat.cast_one,one_mul] using
    (turn_ok root_ok (by decide) (by decide : 1 ≤ 400))

def kappaB := rootTurn.re * rootTurn.re
def centerB := frac 1 2 - kappaB

theorem kappa_ok : Enc kappaB κ := by
  rw [κ,sq]
  exact rootTurn_ok.1.mul rootTurn_ok.1

theorem center_ok : Enc centerB Band.c := by
  have p := frac_ok 1 2 (by decide)
  rw [Int.cast_one,Int.cast_ofNat] at p
  exact p.sub kappa_ok

end Tau
end Ruler170.Wirtinger.Trace
open Ruler170.Wirtinger.Trace.Tau
#check @step_ok
#check @center_ok
#print axioms step_ok
#print axioms center_ok
#print axioms boundary_ok
#print axioms circle_ok
