module

public import Ruler170.RapidSize

/-! Tamaño de los dos residuos y de las filas de la ventana.
La longitud cuenta el término constante. -/

@[expose] public section
open Real Set
namespace Ruler170.Rapid.Control
open Enclose Jets

namespace Shape
variable {n k m : ℕ} {f g : Chart}

theorem scale (F : Shape n k f.list) (a : ℤ) (d : ℕ) (hd : 0 < d) :
    Shape n k (f.scale a d hd).list := F.scaled a

theorem plus (F : Shape n k f.list) (G : Shape n k g.list) :
    Shape n k (f.plus g).list := (F.scaled _).append (G.scaled _)

theorem sub (F : Shape n k f.list) (G : Shape n k g.list) :
    Shape n k (f.sub g).list := F.plus (G.scale _ _ _)

theorem product (F : Shape n k f.list) (G : Shape n m g.list) (d : ℕ) (hd : 0 < d) :
    Shape n (k+m) (Chart.productAt d hd f g).list :=
  ((F.lift.unite.pair G.lift.unite).unite).lower _

theorem whole (F : Shape n k f.list) {b : Grid}
    (l : (2:ℤ)^n ∣ b.s) (r : (2:ℤ)^n ∣ (b.d:ℤ)) :
    Shape n k (b.whole f).list :=
  (F.crop l).append ((F.crop r).scaled _)

theorem reverse (F : Shape n k f.list) {b : Grid}
    (l : (2:ℤ)^n ∣ b.s) (r : (2:ℤ)^n ∣ (b.d:ℤ)) :
    Shape n k (b.reverse f).list :=
  (F.crop l).reflect.append ((F.crop r).reflect.scaled _)

theorem one (h : 0 < k) : Shape n k Offer.one.list :=
  cons.mpr ⟨⟨dvd_zero _,h⟩,nil⟩

theorem high (h : 0 < k) : Shape n k Grid.highRow.list :=
  cons.mpr ⟨⟨dvd_zero _,h⟩,nil⟩

theorem model (b : Grid) (h : 6 ≤ k) : Shape n k b.modelRow.list := by
  apply cons.mpr
  refine ⟨⟨dvd_zero _,?_⟩,nil⟩
  exact h

end Shape

structure Layout (p : Offer) (d : ℕ) : Prop where
  degree : 5 ≤ d
  ratio : 32 * (2*(d:ℝ)+1)^2 ≤ 2^p.depth
  left : (2:ℤ)^p.depth ∣ p.grid.s
  width : (10000:ℤ)*2^p.depth ∣ (p.grid.d:ℤ)
  base : Shape p.depth (d+1) p.g.list
  dual : Shape p.depth (d+1) p.q.list

namespace Layout
variable {p : Offer} {d : ℕ}

theorem grid (L : Layout p d) :
    (2:ℤ)^p.depth ∣ (p.grid.d:ℤ) := dvd_trans (dvd_mul_left _ _) L.width

theorem cut (L : Layout p d) (k : ℤ) :
    10000*(k*p.grid.d/10000 : ℤ) = k*p.grid.d ∧ (2:ℤ)^p.depth ∣ k*p.grid.d/10000 := by
  obtain ⟨w,e⟩ := L.width
  rw [e,show k*(10000*2^p.depth*w) = 2^p.depth*(k*w)*10000 by ring,
    Int.mul_ediv_cancel _ (by decide : (10000:ℤ) ≠ 0)]
  exact ⟨mul_comm _ _,dvd_mul_right _ _⟩

theorem first (L : Layout p d) : Shape p.depth ((2*d+1)+1) p.first.list := by
  rw [show 2*d+1+1 = d+1+(d+1) by omega]
  have F : Shape p.depth (d+1) (p.grid.whole p.g).list :=
    L.base.whole L.left L.grid
  have B : Shape p.depth (d+1) (p.grid.reverse p.g).list :=
    L.base.reverse L.left L.grid
  exact ((L.base.scale _ _ _).mono (by omega)).plus (B.product F p.grid.d p.grid.hd)
    |>.sub (Shape.one (by omega))

theorem second (L : Layout p d) : Shape p.depth ((2*d+1)+1) p.second.list := by
  rw [show 2*d+1+1 = d+1+(d+1) by omega]
  have F : Shape p.depth (d+1) (p.grid.whole p.g).list :=
    L.base.whole L.left L.grid
  have Q : Shape p.depth (d+1) (p.grid.whole p.q).list :=
    L.dual.whole L.left L.grid
  have B : Shape p.depth (d+1) (p.grid.reverse p.q).list :=
    L.dual.reverse L.left L.grid
  have G := (Q.product F p.grid.d p.grid.hd).plus (B.product F p.grid.d p.grid.hd)
  exact ((L.dual.scale _ _ _).mono (by omega)).plus G |>.sub (Shape.one (by omega))

end Layout
end Ruler170.Rapid.Control
#print axioms Ruler170.Rapid.Control.Layout.first
#print axioms Ruler170.Rapid.Control.Layout.second
