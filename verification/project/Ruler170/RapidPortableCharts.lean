module

public import Ruler170.RapidPortableRows

/-! Transporte de la aritmética de gráficos, ventanas y propuestas. -/

@[expose] public section
namespace Ruler170.Portable

def Chart.up (c : Chart) : Rapid.Chart := ⟨c.den,c.pos,c.list⟩
def Grid.up (b : Grid) : Rapid.Grid := ⟨b.d,b.hd,b.s⟩
def Offer.up (p : Offer) : Rapid.Offer := ⟨p.grid.up,p.g.up,p.q.up,p.u,p.depth⟩

namespace Chart
variable (f g : Chart)

theorem plus_up : (f.plus g).up = f.up.plus g.up := rfl
theorem sub_up : (f.sub g).up = f.up.sub g.up := rfl
theorem scaled_eq : scaled = Rapid.Chart.scaled := rfl

theorem product_up (d : ℕ) (h : 0 < d) :
    (productAt d h f g).up = Rapid.Chart.productAt d h f.up g.up := by
  simp only [productAt,Rapid.Chart.productAt,up,lower_eq,height_eq,union_eq,lift_eq,pairs_eq]

theorem sample_up (x : ℤ) : f.sample x = f.up.sample x := by
  rw [sample,Rapid.Chart.sample,sampleRow_eq,active_eq]
  rfl

theorem bounded_up (n : ℕ) (l r : ℤ) (e : ℚ) : f.bounded n l r e = f.up.bounded n l r e := by
  rw [bounded,Rapid.Chart.bounded,inspect_eq]
  rfl

theorem band_up (k l : ℤ) : (f.band k l).up = f.up.band k l := by
  simp only [up,band,Rapid.Chart.band,allAt_eq,scaled_eq]

theorem turned_up (k l : ℤ) : (f.turned k l).up = f.up.turned k l := by
  have E : invert = Rapid.Chart.invert := by
    funext u
    simp only [invert,Rapid.Chart.invert,turn_eq,mul_eq]
  simp only [up,turned,Rapid.Chart.turned,allAt_eq,scaled_eq,E]

end Chart

namespace Grid
variable (b : Grid) (f g : Chart)

theorem front_up : b.front = b.up.front := rfl
theorem whole_up : (b.whole f).up = b.up.whole f.up := Chart.band_up _ _ _
theorem reverse_up : (b.reverse f).up = b.up.reverse f.up := Chart.turned_up _ _ _
theorem pair_up : (b.pair f g).up = b.up.pair f.up g.up := Chart.product_up _ _ _ _
theorem star_up : (b.star f g).up = b.up.star f.up g.up := by
  rw [star,Rapid.Grid.star,pair_up,whole_up,whole_up]

theorem cross_up : (b.cross f g).up = b.up.cross f.up g.up := by
  rw [cross,Rapid.Grid.cross,pair_up,reverse_up,whole_up]

theorem model_up : b.modelRow.up = b.up.modelRow := by
  rw [modelRow,Rapid.Grid.modelRow,qpoly_eq]
  rfl

theorem high_up : highRow.up = Rapid.Grid.highRow := rfl

theorem window_up (n : ℕ) (l r : ℤ) : b.window f n l r = b.up.window f.up n l r := by
  simp only [window,Rapid.Grid.window,front_up,Chart.bounded_up,Chart.sub_up,model_up,high_up,
    show b.up.s = b.s from rfl,show b.up.d = b.d from rfl]
  rfl

end Grid

namespace Offer

variable (p : Offer)

theorem one_up : one.up = Rapid.Offer.one := rfl
theorem weigh_up (a : ℚ) (f : Chart) : (weigh a f).up = Rapid.Offer.weigh a f.up := rfl
theorem first_up : p.first.up = p.up.first := by
  simp only [first,Rapid.Offer.first,up,Chart.sub_up,Chart.plus_up,weigh_up,one_up,Grid.cross_up]

theorem second_up : p.second.up = p.up.second := by
  simp only [second,Rapid.Offer.second,up,Chart.sub_up,Chart.plus_up,weigh_up,one_up,Grid.cross_up,
    Grid.star_up]

theorem dot_up (b : Grid) (f g : Chart) : dot b f g = Rapid.Offer.dot b.up f.up g.up := by
  rw [dot,Rapid.Offer.dot,Chart.sample_up,Grid.pair_up,Grid.reverse_up]

theorem mass_up : p.massQ = p.up.massQ := by
  simp only [massQ,Rapid.Offer.massQ,dot_up,first_up,one_up,up]

theorem box_up (e : ℚ) : p.fitsBox e = p.up.fitsBox e := by
  simp only [fitsBox,Rapid.Offer.fitsBox,up,Grid.front_up,Chart.bounded_up,Grid.window_up,
    Chart.sample_up,show p.grid.up.s = p.grid.s from rfl,show p.grid.up.d = p.grid.d from rfl]

theorem accept_up (e : ℚ) : p.accept e = p.up.accept e := by
  simp only [accept,Rapid.Offer.accept,box_up,dot_up,Chart.bounded_up,first_up,second_up,
    up,show p.grid.up.s = p.grid.s from rfl,show p.grid.up.d = p.grid.d from rfl]
  rfl

end Offer

theorem verify_up (n : ℕ) (p : Offer) :
    verify n p = Rapid.verify n p.up := by
  rw [verify,Rapid.verify,Offer.certify,Rapid.Offer.certify,Offer.accept_up,Offer.mass_up]
  rfl

theorem fromRows_up (d m den : ℕ) (w : Sheet) :
    (fromRows d m den w).up = Rapid.fromRows d m den w := by
  simp only [fromRows,Rapid.fromRows,Chart.up,expand_eq]

theorem offer_up (d m den : ℕ) (s z : ℤ) (g q : Sheet) (depth : ℕ) :
    (offer d m den s z g q depth).up = Rapid.offer d m den s z g q depth := by
  simp only [offer,Rapid.offer,Offer.up,Grid.up,fromRows_up]

end Ruler170.Portable
#print axioms Ruler170.Portable.verify_up
