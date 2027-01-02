module

public import Ruler170.RapidLayout

/-! Margen suficiente cartesiano, expresado en las variables físicas. Las
trazas a ambos lados de los cambios en el modelo van por separado. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Control
open Stationary Enclose

structure Margin (p : Offer) (e : ℚ) : Prop where
  pos : 0 < e
  front : (p.grid.front:ℝ) ∈ axis
  start : p.grid.front ≤ 0.1602
  atom : |p.u - 0.6266| ≤ 0.001
  edge : |p.G p.grid.front| ≤ (e:ℝ)
  dot : |defect p.G p.Q| ≤ (e:ℝ)
  base : ∀ x ∈ Icc (p.grid.front:ℝ) 1, |p.G x| ≤ 1.65
  dual : ∀ x ∈ Icc (p.grid.front:ℝ) 1, |p.Q x| ≤ 1.3
  low : ∀ x ∈ Icc (p.grid.front:ℝ) 0.1602, |p.G x| ≤ 0.00096
  mid : ∀ x ∈ Icc (0.1602:ℝ) 0.8398, |p.G x - quintic (3*x-3/2)| ≤ 0.00096
  high : ∀ x ∈ Icc (0.8398:ℝ) 1, |p.G x - 1.5959| ≤ 0.00096
  primary : ∀ x ∈ Icc (p.grid.front:ℝ) 1, |(p.u:ℝ)*p.G x + phi p.G x - 1| ≤ (e:ℝ)/2
  transpose : ∀ x ∈ Icc (p.grid.front:ℝ) 1, |adj p.u p.G p.Q x - 1| ≤ (e:ℝ)/2

theorem scaled_bound {b : Grid} {f : Chart} {l r : ℤ} {s t M : ℝ}
    (a : (l:ℝ) = b.d*s) (c : (r:ℝ) = b.d*t)
    (bound : ∀ x ∈ Icc s t, |b.value f x| ≤ M) :
    ∀ x ∈ Icc (l:ℝ) r, |f.val x| ≤ M := by
  intro x hx
  obtain ⟨hl,hr⟩ := hx
  rw [a] at hl
  rw [c] at hr
  have E := bound (x/b.d) ⟨(le_div_iff₀ b.pos).mpr (by rwa [mul_comm]),
    (div_le_iff₀ b.pos).mpr (by rwa [mul_comm])⟩
  rwa [Grid.value,mul_div_cancel₀ _ b.pos.ne'] at E

namespace Layout
variable {p : Offer} {d : ℕ} {e : ℚ}

theorem left_grid (L : Layout p d) :
    ((1602*(p.grid.d:ℤ)/10000:ℤ):ℝ) = p.grid.d * 0.1602 := by
  have G : 10000*((1602*(p.grid.d:ℤ)/10000:ℤ):ℝ) = 1602*p.grid.d := by
    exact_mod_cast (L.cut 1602).1
  linarith only [G]

theorem right_grid (L : Layout p d) :
    ((8398*(p.grid.d:ℤ)/10000:ℤ):ℝ) = p.grid.d * 0.8398 := by
  have G : 10000*((8398*(p.grid.d:ℤ)/10000:ℤ):ℝ) = 8398*p.grid.d := by
    exact_mod_cast (L.cut 8398).1
  linarith only [G]

theorem short_ratio (L : Layout p d) : 4*(d:ℝ)^2 ≤ (1/32:ℝ)*2^p.depth := by
  nlinarith only [L.ratio,Nat.cast_nonneg (α:=ℝ) d]

theorem long_ratio (L : Layout p d) :
    4*((2*d+1:ℕ):ℝ)^2 ≤ (1/8:ℝ)*2^p.depth := by
  push_cast
  linarith only [L.ratio]

theorem window (L : Layout p d) (H : Margin p e) :
    p.grid.window p.g p.depth (1602*p.grid.d/10000) (8398*p.grid.d/10000) = true := by
  have A : (p.grid.front:ℝ) ≤ 0.1602 := by
    simpa only [Rat.cast_ofScientific] using (Rat.cast_le (K:=ℝ)).mpr H.start
  have V : ((p.grid.d:ℤ):ℝ) = p.grid.d * (1:ℝ) := by simp
  have C : (0.00096:ℝ) ≤ (1-1/32)*((0.001:ℚ):ℝ) := by norm_num
  have K : 6 ≤ d+1 := Nat.succ_le_succ L.degree
  have B := L.base.sub (Shape.model p.grid K)
  have D := L.base.sub (Shape.high (Nat.succ_pos d))
  simp only [Grid.window,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨H.start,(L.cut 1602).1,(L.cut 8398).1⟩,?_⟩,?_⟩,?_⟩
  · apply sufficient L.left (L.cut 1602).2 (fun j m ↦ (L.base j m).1)
      (fun j m ↦ (L.base j m).2) (by norm_num) (by norm_num) (by norm_num)
      L.short_ratio C
    apply scaled_bound p.grid.knot.symm L.left_grid
    intro x hx
    have h := H.low x hx
    rwa [Offer.G,p.grid.on_grid p.g (show x ∈ Icc (p.grid.front:ℝ) 1 from
      ⟨hx.1,by linarith only [hx.2]⟩)] at h
  · apply sufficient (L.cut 1602).2 (L.cut 8398).2 (fun j m ↦ (B j m).1)
      (fun j m ↦ (B j m).2) (by norm_num) (by norm_num) (by norm_num)
      L.short_ratio C
    apply scaled_bound L.left_grid L.right_grid
    intro x hx
    have h := H.mid x hx
    rw [Grid.value,Chart.sub_val]
    have K := p.grid.model_val (show 0 ≤ x by linarith only [hx.1])
    rw [Grid.value] at K
    rw [K]
    rwa [Offer.G,p.grid.on_grid p.g (show x ∈ Icc (p.grid.front:ℝ) 1 from
      ⟨A.trans hx.1,by linarith only [hx.2]⟩)] at h
  apply sufficient (L.cut 8398).2 L.grid (fun j m ↦ (D j m).1)
    (fun j m ↦ (D j m).2) (by norm_num) (by norm_num) (by norm_num)
    L.short_ratio C
  apply scaled_bound L.right_grid V
  intro x hx
  have h := H.high x hx
  rw [Grid.value,Chart.sub_val]
  have K := p.grid.high_val (show 0 ≤ x by linarith only [hx.1])
  rw [Grid.value] at K
  rw [K]
  rwa [Offer.G,p.grid.on_grid p.g (show x ∈ Icc (p.grid.front:ℝ) 1 from
    ⟨by linarith only [A,hx.1],hx.2⟩)] at h

end Layout
end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.Layout.window
