module

public import Ruler170.NearHeight

/-! Tres integrales en una variable, con el recorte de 0,11 y los cinco tramos del perfil. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

namespace Ruler170.Affine
open Ruler170.Borel Ruler170.Spectral Ruler170.Shares Ruler170.Wirtinger.Trace

open Ruler170.Localization.Drift
namespace Spill

open IntegerAxes
namespace NearPrice
open Wide.Kink

open Ruler170.Enclose Ruler170.Exact.Short Ruler170.Jets.Ranges

open Smooth
open Stationary

open Ruler170.Exact

open RawPrice


open Jets

def window := Icc (0.05:ℝ) 1.11

def downRow : Vec := [5874397957462, -11748458296250, 11744531636425, -7807995067221, 3839099259494, -1424581117463, 366269910755, -48249821939]
def upRow : Vec := [170227510841, 340540499767, 339519155296, 232141427687, 98300984574, 70405840279, -7524757339, 14227566729]
def expRow : Vec := [999999983047, -1999999293607, 1999987449974, -1333208983728, 665913162349, -263794060961, 82096797400, -16060449183]

def baseN : ℤ := 640607676915
def levelN (h : Bool) : ℤ := if h then 198553349209 else 134341920970
def tipN (h : Bool) : ℤ := if h then 1580090918044 else 1607829605333

def start (x : ℝ) :=
  if b₀ ≤ x then (baseN:ℝ)/denom * ev downRow x else 0

def left (s : Setup) (t x : ℝ) :=
  -(if b₀ ≤ x-t then (levelN s.high:ℝ)/denom * ev downRow x else 0) -
    ev expRow t * s.f.val (x-t)

def right (s : Setup) (t x : ℝ) :=
  (if x+t ≤ 1 then (tipN s.high:ℝ)/denom * ev upRow x else 0) -
    ev expRow t * s.g.val (x+t)

def base (s : Setup) (t x : ℝ) := start x + left s t x
def arrow (s : Setup) := project s.u.val s.v.val 43.437619575 (-8.494467828)

inductive Kind where
  | norm
  | both
  | axis

def density (s : Setup) (t x : ℝ) : Kind → ℝ
  | .norm => (base s t x + right s t x - arrow s x)^2
  | .both => base s t x ^ 2 + right s t x ^ 2
  | .axis => arrow s x * (left s t x + right s t x)

def areaAt (s : Setup) (j : Kind) (t : ℝ) := ∫ x in window, density s t x j

def cubic (h : Bool) : Vec :=
  if h then [-1134003,9891698,-20343141,13502701] else
    [-1082811,9871606,-20688190,13915673]

def fit (h : Bool) (t : ℝ) := Enclose.eval (cubic h) t / 10^6

theorem bend (h : Bool) {t : ℝ} (p : 0.16019 ≤ t) (z : ℝ) :
    2*fit h t - fit h (t+z) - fit h (t-z) ≤ 29*z^2 := by
  cases h <;> norm_num [fit,cubic,Enclose.eval] <;>
    linarith only [mul_le_mul_of_nonneg_right p (sq_nonneg z),sq_nonneg z]

theorem steps {x : ℝ} {a : ℕ} (e : HoldsAt x a) :
    (b₀ ≤ x ↔ 0 < a) ∧ (x ≤ 1 ↔ a < 4) := by
  have P : b₀ ∈ Icc (0.16:ℝ) 0.17 := by norm_num [b₀]
  match a with
  | 0 =>
    change x < b₀ at e
    exact ⟨iff_of_false e.not_ge (lt_irrefl _),iff_of_true (by linarith [P.2]) (by decide)⟩
  | 1 | 2 | 3 =>
    rw [HoldsAt] at e
    norm_num
    constructor <;> linarith [P.1,P.2,e.1,e.2]
  | a+4 =>
    change 1 < x at e
    exact ⟨iff_of_true (by linarith [P.2]) (by omega),iff_of_false e.not_ge (by omega)⟩

end NearPrice

end Spill
end Ruler170.Affine
open Ruler170.Affine.Spill
#check @NearPrice.bend
#check @NearPrice.steps
#print axioms NearPrice.bend
#print axioms NearPrice.steps
