module

public import SparseRulers.CarryDigits
public import SparseRulers.Cylinder

@[expose] public section

/-! # Folding one finite cyclic coordinate into the ordinary height -/

namespace SparseRulers.Cylinder

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {v h : ℕ}

private theorem choose_carries (P : CarryDigits v) :
    ∃ c : ℕ → ℕ, (∀ r, c r ≤ 1) ∧ ∀ r < v, r ∉ P.bad → ∀ e : ℕ, e ≤ 1 →
      Measures P.points ((r : ℤ)+e-v*c r) := by
  classical
  have h (r : ℕ) : ∃ c : ℕ, c ≤ 1 ∧ ∀ (_ : r < v) (_ : r ∉ P.bad) (e : ℕ), e ≤ 1 →
      Measures P.points ((r : ℤ)+e-v*c) := by
    by_cases hg : r < v ∧ r ∉ P.bad
    · obtain ⟨c,hc,h⟩ := P.shared r hg.1 hg.2
      exact ⟨c,hc,fun _ _ ↦ h⟩
    · exact ⟨0,by decide,fun hi hn ↦ (hg ⟨hi,hn⟩).elim⟩
  choose c hc hm using h
  exact ⟨c,hc,hm⟩

private theorem tag_carry [NeZero h] (x y : ZMod h) (s : ℕ) (hs : s < h)
    (he : x-y = s) : ∃ e : ℕ, e ≤ 1 ∧ (x.val : ℤ)-y.val = s-h*e := by
  have hx : x = y + (s : ZMod h) := by rw [← he]; abel
  subst x
  have hv : (s : ZMod h).val = s := ZMod.val_natCast_of_lt hs
  by_cases hlt : y.val + (s : ZMod h).val < h
  · refine ⟨0,by decide,?_⟩
    rw [ZMod.val_add_of_lt hlt,hv]
    push_cast
    ring
  · refine ⟨1,by decide,?_⟩
    rw [ZMod.val_add_of_le (Nat.le_of_not_gt hlt),hv]
    omega

private theorem inside_row {j n c : ℕ} (hj : j < n) (hlast : j ≠ n-1) (hc : c ≤ 1) :
    j+c < n := by omega

private theorem fold_counts [NeZero h] (C : Cylinder (G × ZMod h)) (P : CarryDigits v)
    (hv : 0 < v) : ∃ S : Cylinder G, S.length = C.length*v*h ∧
      S.marks.card ≤ C.marks.card*P.points.card ∧ S.exceptions.card ≤
      v*C.exceptions.card + C.length*P.bad.card*(Fintype.card G*h) + v*(Fintype.card G*h) := by
  classical
  obtain ⟨c,hc,hshared⟩ := choose_carries P
  let encode (j r s : ℕ) := (j*v+r)*h+s
  let liftMark (x : ℤ × G × ZMod h) (u : ℕ) : ℤ × G :=
    ((x.1*(v : ℤ)+u)*h+x.2.2.val,x.2.1)
  let marks := (C.marks ×ˢ P.points).image fun x ↦ liftMark x.1 x.2
  let old := (range v ×ˢ C.exceptions).image (fun x ↦
    (encode (x.2.1-c x.1) x.1 x.2.2.2.val,x.2.2.1))
  let fine := ((range C.length ×ˢ P.bad) ×ˢ (univ : Finset (G × ZMod h))).image
    (fun x ↦ (encode x.1.1 x.1.2 x.2.2.val,x.2.1))
  let last := (range v ×ˢ (univ : Finset (G × ZMod h))).image
    (fun x ↦ (encode (C.length-1) x.1 x.2.2.val,x.2.1))
  have hh := NeZero.pos h
  have hmem {x u} (hx : x ∈ C.marks) (hu : u ∈ P.points) : liftMark x u ∈ marks :=
    mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩
  refine ⟨{
    length := C.length*v*h
    pos := Nat.mul_pos (Nat.mul_pos C.pos hv) hh
    marks := marks
    exceptions := (old ∪ fine) ∪ last
    bounds := ?_
    covers := ?_
  },rfl,
    card_image_le.trans_eq (card_product ..),?_⟩
  · intro z hz
    obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hu⟩ := mem_product.mp hx
    obtain ⟨hlo,hhi⟩ := C.bounds x hx
    have hu' := P.bounded u hu
    have ht := x.2.2.val_lt
    change 0 ≤ (x.1*(v : ℤ)+u)*h+x.2.2.val ∧ _ < ((C.length*v*h : ℕ) : ℤ)
    refine ⟨by positivity,?_⟩
    have h1 : x.1+1 ≤ C.length := by omega
    have h2 : x.1*v+u+1 ≤ (C.length : ℤ)*v := by
      nlinarith [mul_le_mul_of_nonneg_right h1 (show (0:ℤ) ≤ v by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 (show (0:ℤ) ≤ h by positivity),
      (by exact_mod_cast ht : (x.2.2.val : ℤ) < h)]
  · intro d hd g hz
    let s := d%h
    let r := d/h%v
    let j := d/h/v
    have hs : s < h := Nat.mod_lt _ hh
    have hr : r < v := Nat.mod_lt _ hv
    have hj : j < C.length := (Nat.div_lt_iff_lt_mul hv).mpr ((Nat.div_lt_iff_lt_mul hh).mpr hd)
    have heq : encode j r s = d := by
      dsimp [encode,j,r,s]
      rw [Nat.mul_comm (d/h/v), Nat.div_add_mod, Nat.mul_comm (d/h), Nat.div_add_mod]
    have hval : (s : ZMod h).val = s := ZMod.val_natCast_of_lt hs
    have hlast : j ≠ C.length-1 := by
      intro he
      apply hz
      exact mem_union_right _ (mem_image.mpr ⟨(r,(g,(s:ZMod h))),
        mem_product.mpr ⟨mem_range.mpr hr,mem_univ _⟩, by simp only [← he,hval,heq]⟩)
    have hfine : r ∉ P.bad := by
      intro he
      apply hz
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨((j,r),(g,(s:ZMod h))),
        mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr hj,he⟩,mem_univ _⟩,
        by simp only [hval,heq]⟩))
    have hold : (j+c r,g,(s:ZMod h)) ∉ C.exceptions := by
      intro he
      apply hz
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(r,(j+c r,g,(s:ZMod h))),
        mem_product.mpr ⟨mem_range.mpr hr,he⟩,by simp only [hval,Nat.add_sub_cancel,heq]⟩))
    obtain ⟨x,hx,y,hy,hxy⟩ := C.covers (j+c r) (inside_row hj hlast (hc r)) (g,(s:ZMod h)) hold
    have hheight : x.1-y.1 = (j : ℤ)+c r := by
      simpa only [Prod.fst_sub,Nat.cast_add] using congrArg Prod.fst hxy
    have htag : x.2.2 - y.2.2 = (s:ZMod h) := congrArg (fun z : ℤ × G × ZMod h ↦ z.2.2) hxy
    obtain ⟨e,he,ht⟩ := tag_carry _ _ s hs htag
    obtain ⟨u,hu,w,hw,huw⟩ := hshared r hr hfine e he
    refine ⟨_,hmem hx hu,_,hmem hy hw,Prod.ext ?_ (congrArg (fun z : ℤ × G × ZMod h ↦ z.2.1) hxy)⟩
    change (x.1*v+u)*h+x.2.2.val - ((y.1*v+w)*h+y.2.2.val) = (d:ℤ)
    rw [← heq]
    dsimp [encode]
    linear_combination (h:ℤ)*v*hheight + (h:ℤ)*huw + ht
  · have h1 : old.card ≤ v*C.exceptions.card := card_image_le.trans_eq (by simp)
    have h2 : fine.card ≤ C.length*P.bad.card*(Fintype.card G*h) :=
      card_image_le.trans_eq (by simp [Fintype.card_prod, ZMod.card])
    have h3 : last.card ≤ v*(Fintype.card G*h) :=
      card_image_le.trans_eq (by simp [Fintype.card_prod, ZMod.card])
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add h1 h2)) h3)

/-- Eliminating one cyclic coordinate costs an arbitrarily small amount of normalized mass.
The last height band contributes the reciprocal of the old length to the exceptional fraction. -/
theorem fold [NeZero h] (C : Cylinder (G × ZMod h)) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Cylinder G, 2*C.length ≤ S.length ∧ S.mass ≤ C.mass+ε ∧
      S.loss ≤ C.loss + 1/(C.length : ℝ) + ε := by
  have hmass : 0 ≤ C.mass := by unfold mass; positivity
  let η := min ε (ε/(1+C.mass))
  have hη : 0 < η := lt_min hε (by positivity)
  obtain ⟨v,hv₂,hv,P,hcount,hbad⟩ := CarryDigits.arbitrarily_large η hη 2
  obtain ⟨S,hL,hmarks,hexc⟩ := fold_counts C P hv
  have hh := NeZero.pos h
  have hlen := C.pos
  have hlen' : 0 < (C.length : ℝ) := by exact_mod_cast hlen
  have hvol : (S.length : ℝ)*Fintype.card G =
      ((C.length : ℝ)*Fintype.card (G × ZMod h))*v := by
    rw [hL, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hvol0 : 0 < (C.length : ℝ)*Fintype.card (G × ZMod h) := by positivity
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast hv
  refine ⟨S,?_,?_,?_⟩
  · rw [hL]
    nlinarith only [Nat.mul_le_mul_left C.length hv₂, Nat.mul_le_mul_left (C.length*v) hh]
  · have hm : (S.marks.card : ℝ) ≤ C.marks.card*((1+η)*Real.sqrt v) :=
      (by exact_mod_cast hmarks : _ ≤ _).trans
        (mul_le_mul_of_nonneg_left hcount (by positivity))
    have hs : 0 < Real.sqrt ((C.length : ℝ)*Fintype.card (G × ZMod h)) := Real.sqrt_pos.mpr hvol0
    have hs' : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
    have h : S.mass ≤ C.mass*(1+η) := by
      unfold mass
      rw [hvol, Real.sqrt_mul hvol0.le, div_le_iff₀ (mul_pos hs hs')]
      convert hm using 1
      field_simp
    have hη' := (le_div_iff₀ (by positivity : (0:ℝ)<1+C.mass)).mp
      (show η ≤ ε/(1+C.mass) from min_le_right ..)
    linarith only [h,hη',hη]
  · have he : (S.exceptions.card : ℝ) ≤
        v*C.exceptions.card + C.length*(η*v)*(Fintype.card G*h) + v*(Fintype.card G*h) := by
      have hc : (S.exceptions.card : ℝ) ≤ v*C.exceptions.card +
          C.length*(P.bad.card : ℝ)*(Fintype.card G*h) + v*(Fintype.card G*h) := by
        exact_mod_cast hexc
      apply hc.trans
      gcongr
    have h : S.loss ≤ C.loss + 1/(C.length : ℝ) + η := by
      unfold loss
      rw [hvol, div_le_iff₀ (mul_pos hvol0 hv0), Fintype.card_prod, ZMod.card]
      push_cast
      apply he.trans_eq
      field_simp
      ring
    linarith only [h, show η ≤ ε from min_le_left ..]

end SparseRulers.Cylinder
