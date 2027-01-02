module

public import Ruler170.FocusDigits
public import Ruler170.LaplaceSum
public import Ruler170.LaplaceStep

/-! Rotación de la tabla, con una cota por paso independiente del tono.
La primera muestra está una milésima antes del origen. -/

@[expose] public section
open Real Set
open scoped ComplexConjugate
namespace Ruler170.Focus
open Ruler170.Harmonic.Laplace

def Col.seed (t : Col) : Gaussian := (Gaussian.mk 0 t.p).seed (1000*D)
def Col.check (t : Col) : Bool := t.fit t.seed.x t.seed.y

noncomputable section

def node (j : ℕ) : ℝ := ((j:ℝ)-1)/1000

theorem spos : (0:ℝ) < S := by norm_num [S]
theorem dpos : (0:ℝ) < D := by norm_num [D]

namespace Col

def rate (t : Col) : ℝ := (t.p:ℝ)/D
def tone (t : Col) (x : ℝ) : ℂ := rot (t.rate*x)
def code (t : Col) (j : ℕ) : ℂ := ⟨t.cosine j,t.sine j⟩

theorem tone_unit (t : Col) (x : ℝ) : ‖t.tone x‖ = 1 := rot_norm _

theorem seed_close {t : Col} (h : t.p ≤ 1000*D) :
    ‖t.seed.val - S * t.tone (1/1000)‖ ≤ 3 := by
  let z := Gaussian.mk 0 t.p
  have b : z.weight ≤ ((1000*D:ℕ):ℤ) := by
    simpa [Gaussian.weight,z] using (show (t.p:ℤ) ≤ ((1000*D:ℕ):ℤ) by exact_mod_cast h)
  have m := Gaussian.seed_error z (show 0 < 1000*D by decide) b
  have v : z.val = (t.p:ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z]
  have e : z.val / ((1000*D:ℕ):ℂ) = (↑(t.rate*(1/1000)):ℂ)*Complex.I := by
    rw [v,rate]
    push_cast
    have d : (D:ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by decide)
    field_simp
  rw [e] at m
  exact m

theorem tone_succ (t : Col) (j : ℕ) :
    t.tone (node (j+1)) = t.tone (node j) * t.tone (1/1000) := by
  unfold tone rot node
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem first {t : Col} (h : t.check = true) : ‖t.code 0 - S * t.tone (node 0)‖ ≤ 3 := by
  obtain ⟨_,i,_,_,x,y,_⟩ := fit_rows h
  have a : t.code 0 = conj t.seed.val := by
    apply Complex.ext <;> simp [code,x,y]
  have c : t.tone (node 0) = conj (t.tone (1/1000)) := by
    unfold tone rot node
    rw [← Complex.exp_conj]
    congr 1
    rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  rw [a,c,show (S:ℂ)*conj (t.tone (1/1000)) = conj ((S:ℂ)*t.tone (1/1000)) by simp,
    ← map_sub,Complex.norm_conj]
  exact seed_close i

theorem uniform {t : Col} (h : t.check = true) {j : ℕ} (hj : j < 1003) :
    ‖t.code j‖ ≤ 4*(S:ℝ) := by
  obtain ⟨_,_,p,q,_⟩ := fit_rows h
  have b : |(t.cosine j:ℝ)| ≤ 2*(S:ℝ) := by
    exact_mod_cast (show |t.cosine j| ≤ 2*(S:ℤ) from p.2 j hj)
  have d : |(t.sine j:ℝ)| ≤ 2*(S:ℝ) := by
    exact_mod_cast (show |t.sine j| ≤ 2*(S:ℤ) from q.2 j hj)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(t.cosine j:ℝ)|+|(t.sine j:ℝ)| ≤ _
  linarith only [b,d]

theorem rounding {t : Col} (h : t.check = true) {j : ℕ} (hj : j < 1002) :
    ‖(S:ℂ)*t.code (j+1) - t.seed.val*t.code j‖ ≤ 8*(S:ℝ) := by
  obtain ⟨_,_,_,_,_,_,a⟩ := fit_rows h
  obtain ⟨x,y⟩ := a j hj
  have b := add_le_add x y
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [code,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,add_zero,Gaussian.val_x,Gaussian.val_y]
  rw [add_comm ((t.seed.x:ℝ)*(t.sine j:ℝ))]
  rw [show 8*(S:ℝ)=4*(S:ℝ)+4*(S:ℝ) by ring]
  exact_mod_cast b

private theorem via (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem one_step {t : Col} (h : t.check = true) {j : ℕ} (hj : j < 1002) :
    ‖t.code (j+1) - t.tone (1/1000)*t.code j‖ ≤ 20 := by
  have b := seed_close (fit_rows h).2.1
  have m := uniform h (show j < 1003 by omega)
  apply le_of_mul_le_mul_left _ spos
  rw [← Complex.norm_natCast S,← norm_mul,mul_sub,← mul_assoc]
  have z := via ((S:ℂ)*t.code (j+1)) (t.seed.val*t.code j)
    ((S:ℂ)*t.tone (1/1000)*t.code j)
  rw [← sub_mul,norm_mul] at z
  rw [Complex.norm_natCast]
  linarith only [z,rounding h hj,mul_le_mul b m (norm_nonneg _) (by norm_num)]

theorem approximation {t : Col} (h : t.check = true) {j : ℕ} (hj : j < 1003) :
    ‖t.code j - S*t.tone (node j)‖ ≤ 24000 := by
  suffices a : ‖t.code j - S*t.tone (node j)‖ ≤ 3+20*(j:ℝ) by
    have d : (j:ℝ) < 1003 := by exact_mod_cast hj
    linarith only [a,d]
  induction j with
  | zero => simpa using first h
  | succ j ih =>
    have e := via (t.code (j+1)) (t.tone (1/1000)*t.code j)
      ((S:ℂ)*t.tone (node (j+1)))
    apply e.trans
    have d : t.tone (1/1000)*t.code j - S*t.tone (node (j+1)) =
        t.tone (1/1000)*(t.code j-S*t.tone (node j)) := by
      rw [tone_succ]
      ring
    rw [d,norm_mul,tone_unit,one_mul,Nat.cast_succ]
    linarith only [one_step h (show j < 1002 by omega),ih (by omega)]

end Col
end
end Ruler170.Focus
open Ruler170.Focus
#print axioms Col.first
#print axioms Col.rounding
#print axioms Col.approximation
