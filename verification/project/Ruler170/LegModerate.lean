module

public import Ruler170.LegTailA
public import Ruler170.LegTailB
public import Ruler170.LegTailC
public import Ruler170.LegTailG43
public import Ruler170.LegTailG80c

/-! Filtros completos en las cinco franjas de Legendre, antes de elegir el frente. -/

@[expose] public section
open MeasureTheory Set
namespace Ruler170.FinitePoly
open Ruler170.Enclose Ruler170.Jets
noncomputable section

open Ruler170.Affine.Spill.Filtration

theorem use_row {p : Pair} {D E v : ℝ} (s : Slab p 1 D 0.055 11.4)
    (j : ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 0.22 → Signs p a 1)
    (t : ∀ {r v : ℝ}, 0 ≤ r → r ≤ 0.055 → Assembly.cut E ≤ v → Tail p r D v)
    (l : Assembly.cut E ≤ v) (u : v ≤ Assembly.cut D) (a : 0 < v) :
    ∃ n : Pair, Row n v := by
  have H : D^2*v ≤ 0.95*0.055^2 := by
    refine (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans_eq ?_
    have Q := s.scale
    rw [Assembly.cut]
    field_simp
  have R := (dilate_pos s.scale a).le
  have P := dilate_le s.scale (by norm_num : (0:ℝ) ≤ 0.055) H
  exact s.admissible a (by norm_num) H (by split <;> norm_num)
    (j ⟨by linarith only [R],by linarith only [P]⟩) (t R P l)

theorem moderate {v : ℝ} (l : Assembly.cut 358 ≤ v) (h : v ≤ 0.00001622) :
    ∃ n : Pair, Row n v := by
  have m : 0 < v := lt_of_lt_of_le (by norm_num [Assembly.cut]) l
  rcases le_total (Assembly.cut 16) v with a|a
  · exact use_row LegA.slab LegA.signs LegA.beyond a
      (h.trans (by norm_num [Assembly.cut])) m
  rcases le_total (Assembly.cut 21) v with b|b
  · exact use_row LegB.slab LegB.signs LegB.beyond b a m
  rcases le_total (Assembly.cut 43.5) v with c|c
  · exact use_row LegC.slab LegC.signs LegC.beyond c b m
  rcases le_total (Assembly.cut 80) v with d|d
  · exact use_row LegG43.slab LegG43.signs LegG43.beyond d c m
  exact use_row LegG80c.slab LegG80c.signs LegG80c.beyond l d m

def SmallFamily : Prop :=
  ∀ v ∈ Ioo (0:ℝ) (Assembly.cut 358), ∃ n : Pair, Row n v

theorem combine (g : SmallFamily) : Family := by
  intro v h
  rcases lt_or_ge v (Assembly.cut 358) with s|s
  · exact g v ⟨h.1,s⟩
  exact moderate s h.2

end
end Ruler170.FinitePoly
#check @Ruler170.FinitePoly.use_row
#check @Ruler170.FinitePoly.moderate
#check @Ruler170.FinitePoly.SmallFamily
#check @Ruler170.FinitePoly.combine
#print axioms Ruler170.FinitePoly.moderate
#print axioms Ruler170.FinitePoly.combine
