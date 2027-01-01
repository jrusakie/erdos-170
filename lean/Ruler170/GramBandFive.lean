module

public import Ruler170.GramBandAverage

/-! Cinco muestras de K bastan para todos los términos de la banda en τ. -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

namespace Ruler170.Wirtinger.Band
open Ruler170.Forms Ruler170.Spectral
open Ruler170.Stationary (b₀)

/-- Las muestras son valores de la fórmula cerrada de seno, incluso en cero. -/
def five (z : ℝ) :=
  (194*K z + 24*(K (z+dx) + K (z-dx)) - (K (z+2*dx) + K (z-2*dx)))/240

theorem five_wave (z : ℝ) :
    five z = 97/120 * wave z + evenWave z 1 / 5 - evenWave z 2 / 120 := by
  simp only [evenWave,five,closed,mul_one,mul_comm dx (2:ℝ)]
  ring

theorem five_poly (z : ℝ) : 2*nextApprox z 1 =
    97/120 * wave z + waveApprox z 1 / 5 - waveApprox z 2 / 120 := by
  unfold nextApprox waveApprox
  ring

theorem five_error (z : ℝ) : |2*meanH z 1 - five z| ≤ 6.16e-8 := by
  have p := primitive_error z
  have q := wave_error z (s := 1) (by norm_num)
  have r := wave_error z (s := 2) (by norm_num)
  rw [five_wave,abs_le]
  constructor <;> linarith only [abs_le.mp p,abs_le.mp q,abs_le.mp r,five_poly z]

theorem compressed_five (i j : Cell) :
    |compressed i j - dx*five (lag i j)| ≤ dx * 6.16e-8 := by
  have H : compressed i j = dx * (2 * meanH (lag i j) 1) := by
    have := dx_pos
    rw [compressed,meanH,mul_one]
    field_simp
  rw [H,← mul_sub,abs_mul,abs_of_pos dx_pos]
  exact mul_le_mul_of_nonneg_left (five_error _) dx_pos.le

end Ruler170.Wirtinger.Band

namespace Ruler170.Wirtinger.Trace
open Ruler170.Forms Ruler170.Spectral

def tauFive (d : Cell) :=
  (diagonalTerm 0.6219 - (Gram.margin + 5*Gram.edge^2/(4*gap 0.6219)))*kr 0 d +
    0.6219*(dx*Band.five (Band.lag 0 d)) + E 0 d/(2*0.6219) -
      (5*0.6219^2/gap 0.6219)*Band.D 0 d

theorem tauFive_error (d : Cell) :
    |2^60 * profileTau 0.6219 d - 2^60 * tauFive d| ≤ 30000000 := by
  have e : 2^60 * profileTau 0.6219 d - 2^60 * tauFive d =
      2^60 * 0.6219 * (Band.compressed 0 d - dx*Band.five (Band.lag 0 d)) := by
    unfold profileTau tauFive
    ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^60 * 0.6219)]
  refine (mul_le_mul_of_nonneg_left (Band.compressed_five 0 d) (by norm_num)).trans ?_
  linarith only [Band.mesh_upper]

theorem tau_of_five {d : Cell} {x : ℤ}
    (h : EntryApprox (2^60 * tauFive d) x 52000000 (2^69)) :
    ProfileBudget.wideTau.tau.At 60 (profileTau 0.6219 d) x := by
  refine ⟨?_,h.bound⟩
  change |2^60 * profileTau 0.6219 d - (x:ℝ)| ≤ 82231274.2195
  exact (abs_sub_le _ (2^60 * tauFive d) _).trans
    ((add_le_add (tauFive_error d) h.error).trans (by norm_num))

end Ruler170.Wirtinger.Trace

open Ruler170.Wirtinger.Band Ruler170.Wirtinger.Trace
#check @compressed_five
#check @tau_of_five
#print axioms five_error
#print axioms compressed_five
#print axioms tauFive_error
#print axioms tau_of_five
