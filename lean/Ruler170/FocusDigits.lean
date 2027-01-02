module

public import Ruler170.FocusData
public import Ruler170.FocusWord

/-! Lectura de la rotación entera entre dos nodos sucesivos. -/

@[expose] public section
open Ruler170.Gram.Digits
namespace Ruler170.Focus

theorem raw_rep {n : ℕ} (h : Col.validDigits n = true) : (raw n).Rep (atNode n) := by
  have b : n &&& mask radix 1003 61 = n := by
    have e : ∀ i, spread i = ones radix i := fun _ ↦ rfl
    unfold Col.validDigits at h
    rw [e,← mask] at h
    exact beq_iff_eq.mp h
  obtain ⟨k,d⟩ := masked_bound (w := 160) (t := 61) (by decide) (by decide) b
  rw [show (2:ℕ)^160 = radix from rfl] at k d
  let f (i : ℕ) : ℤ := Gram.Digits.digit radix n i
  have q : pack radix 1003 f = n := by
    unfold f
    rw [← cast_packNat,recover,Nat.mod_eq_of_lt k]
  have w : (pad:ℤ) = pack radix 1003 (fun _ ↦ (S:ℤ)) := by
    rw [pad,Nat.cast_mul]
    exact (Word.rep_const S).1
  constructor
  · have u : atNode n = fun j ↦ f j - (S:ℤ) := rfl
    simp only [u,raw,pack_sub,q,w]
  intro j hj
  change |(Gram.Digits.digit radix n j:ℤ) - S| ≤ 2*(S:ℤ)
  have z : (Gram.Digits.digit radix n j:ℤ) < 3*(S:ℤ) := by
    have m : Gram.Digits.digit radix n j < 3*S := (d j hj).trans_le (by decide)
    exact_mod_cast m
  rw [abs_le]
  have m := Int.natCast_nonneg (Gram.Digits.digit radix n j)
  omega

theorem raw_next {n j : ℕ} (h : Col.validDigits n = true) (b : j < 1002) :
    Reads (raw n).next j (atNode n (j+1)) := by
  have g : (raw n).good = true := by
    change decide ((2:ℤ)*S < 2^159) = true
    decide
  simpa only [Word.dropOne,ite_eq_left b] using aligned ((raw_rep h).next g) j

namespace Col

theorem close_bound {w : Word} {x : ℤ} {j : ℕ}
    (b : close w = true) (h : j < 1002) (s : Reads w j x) :
    |x| ≤ 4*(S:ℤ) := by
  simp only [close,Bool.and_eq_true] at b
  have e := aligned (Word.rep_const (4*(S:ℤ))) j
  have l := (e.sub s).nonneg h (by decide) b.1
  have r := (e.add s).nonneg h (by decide) b.2
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩

theorem fit_rows {t : Col} {a b : ℤ} (e : t.fit a b = true) :
    0 < t.p ∧ t.p ≤ 1000*D ∧ (raw t.x).Rep t.cosine ∧ (raw t.y).Rep t.sine ∧
    t.cosine 0 = a ∧ t.sine 0 = -b ∧
    ∀ j < 1002,
      |(S:ℤ)*t.cosine (j+1) - (a*t.cosine j - b*t.sine j)| ≤ 4*(S:ℤ) ∧
      |(S:ℤ)*t.sine (j+1) - (b*t.cosine j + a*t.sine j)| ≤ 4*(S:ℤ) := by
  simp only [fit,recurrent,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨l,h⟩,x⟩,y⟩,⟨⟨⟨i,k⟩,u⟩,v⟩⟩ := e
  refine ⟨l,h,raw_rep x,raw_rep y,i,k,?_⟩
  intro j hj
  have p := aligned (raw_rep x) j
  have q := aligned (raw_rep y) j
  exact ⟨close_bound u hj (((raw_next x hj).scale S).sub ((p.scale a).sub (q.scale b))),
    close_bound v hj (((raw_next y hj).scale S).sub ((p.scale b).add (q.scale a)))⟩

end Col
end Ruler170.Focus
open Ruler170.Focus
#print axioms raw_rep
#print axioms Col.fit_rows
