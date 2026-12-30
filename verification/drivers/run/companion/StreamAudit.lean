module
public import Ruler170.RapidEmit

/- Private experiment for problem 170. The definitions and integer conventions
   are from Ruler170.RapidPortable. This variant combines products as they
   are formed and computes scalar products without a sheet of the result.
   Nothing in the source tree being audited imports this file. -/
@[expose] public section
namespace Ruler170.Streaming
open Portable

def grouped (u v : Sheet) : Sheet :=
  u.foldr (fun p tail => v.foldr (fun q acc => collect (multiply p q) acc) tail) []

theorem grouped_eq (u v : Sheet) : grouped u v = unionAt (pairs u v) := by
  simp only [grouped,unionAt,pairs,List.foldr_flatMap,List.foldr_map]

def lifted (f : Chart) : Sheet := unionAt (f.list.map liftKnot)

def pair (b : Grid) (f g : Chart) : Chart :=
  let v := grouped (lifted f) (lifted g)
  let n := height v
  ⟨b.d*n.factorial*(f.den*g.den),
    Nat.mul_pos (Nat.mul_pos b.hd (Nat.factorial_pos n)) (Nat.mul_pos f.pos g.pos),
    v.map (lowerKnot n)⟩

theorem pair_eq (b : Grid) (f g : Chart) : pair b f g = b.pair f g := by
  simp only [pair,grouped_eq,lifted,Grid.pair,Chart.productAt]

/-- At zero, a knot strictly to the right contributes nothing. The coordinate
    is local, so no inverse change of basis is needed before Horner evaluation. -/
def scalar (p : Knot) : ℚ :=
  if p.1 ≤ 0 then
    (sampleRow (-p.1) (decode p.2.length p.2 0) : ℚ) / p.2.length.factorial
  else 0

theorem scalar_eq (p : Knot) : (scalar p:ℝ) = Rapid.beam p 0 := by
  have H := Rapid.decoded p.2.length p.2 0 (0-(p.1:ℝ)) (by simp)
  rw [Nat.factorial_zero,Nat.cast_one,one_mul,← Jets.E_eq,zero_sub] at H
  rw [scalar,Rapid.beam]
  by_cases hp : p.1 ≤ 0
  · have h : (p.1:ℝ) ≤ 0 := by exact_mod_cast hp
    have q : (p.2.length.factorial:ℝ) ≠ 0 := by positivity
    rw [ite_eq_left hp,ite_eq_left h,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,
      sampleRow_eq,decode_eq,Rapid.sampleRow_ok,Int.cast_neg,zero_sub,H,mul_div_cancel_left₀ _ q]
  · have h : ¬ (p.1:ℝ) ≤ 0 := by exact_mod_cast hp
    rw [ite_eq_right hp,ite_eq_right h,Rat.cast_zero]

def pay (p q : Knot) (acc : ℚ) :=
  if p.1 + q.1 ≤ 0 then scalar (multiply p q) + acc else acc

theorem pay_eq (p q : Knot) (acc : ℚ) : pay p q acc = scalar (multiply p q) + acc := by
  by_cases h : p.1 + q.1 ≤ 0
  · exact ite_eq_left h
  · rw [pay,ite_eq_right h,scalar,ite_eq_right (show ¬ (multiply p q).1 ≤ 0 from h),zero_add]

def sumPairs (u v : Sheet) : ℚ :=
  u.foldr (fun p tail => v.foldr (fun q acc => pay p q acc) tail) 0

theorem sumRows (u : Sheet) :
    (((u.foldr (fun p (acc : ℚ) => scalar p + acc) 0):ℚ):ℝ) = Rapid.beams u 0 := by
  induction u with
  | nil => simp only [List.foldr_nil,Rat.cast_zero,Rapid.beams_nil]
  | cons p u ih =>
    rw [List.foldr_cons,Rat.cast_add,scalar_eq,ih,Rapid.beams_cons]

theorem sumPairs_eq (u v : Sheet) :
    (sumPairs u v:ℝ) = Rapid.beams (Rapid.pairs u v) 0 := by
  rw [← pairs_eq,← sumRows]
  simp only [sumPairs,pairs,List.foldr_flatMap,List.foldr_map,pay_eq]

def atZero (b : Grid) (f g : Chart) : ℚ :=
  sumPairs (lifted f) (lifted g) / ((b.d:ℚ)*((f.den:ℚ)*(g.den:ℚ)))

theorem unnormalized (d : ℕ) (hd : 0 < d) (f g : Rapid.Chart) :
    (Rapid.Chart.productAt d hd f g).val 0 =
      Rapid.beams (Rapid.pairs (Rapid.unionAt (f.list.map Rapid.liftKnot))
        (Rapid.unionAt (g.list.map Rapid.liftKnot))) 0 / ((d:ℝ)*((f.den:ℝ)*(g.den:ℝ))) := by
  let v := Rapid.unionAt (Rapid.pairs (Rapid.unionAt (f.list.map Rapid.liftKnot))
    (Rapid.unionAt (g.list.map Rapid.liftKnot)))
  have fact : (0:ℝ) < (Rapid.height v).factorial := by exact_mod_cast Nat.factorial_pos (Rapid.height v)
  have df := f.positive
  have dg := g.positive
  have dv : (0:ℝ) < d := by exact_mod_cast hd
  unfold v at fact
  simp only [Rapid.Chart.val,Rapid.Chart.productAt,Nat.cast_mul,Rapid.lower_ok _ _ _ le_rfl,
    Rapid.unionAt_ok]
  field_simp

theorem atZero_eq (b : Grid) (f g : Chart) : atZero b f g = (b.pair f g).sample 0 := by
  apply Rat.cast_injective (α := ℝ)
  rw [atZero,Rat.cast_div,sumPairs_eq,Chart.sample_up,Grid.pair_up,Rapid.Chart.sample_ok,
    Int.cast_zero,Rapid.Grid.pair,unnormalized]
  simp only [lifted,union_eq,lift_eq,Grid.up,Chart.up,Rat.cast_mul,Rat.cast_natCast]

def dot (b : Grid) (q f : Chart) := atZero b (b.reverse q) f

theorem dot_eq (b : Grid) (q f : Chart) : dot b q f = Offer.dot b q f :=
  atZero_eq b (b.reverse q) f

def first (p : Offer) :=
  ((Offer.weigh p.u p.g).plus (pair p.grid (p.grid.reverse p.g) (p.grid.whole p.g))).sub Offer.one

def second (p : Offer) :=
  ((Offer.weigh p.u p.q).plus
    ((pair p.grid (p.grid.whole p.q) (p.grid.whole p.g)).plus
      (pair p.grid (p.grid.reverse p.q) (p.grid.whole p.g)))).sub Offer.one

theorem first_eq (p : Offer) : first p = p.first := by
  simp only [first,pair_eq,Offer.first,Grid.cross]

theorem second_eq (p : Offer) : second p = p.second := by
  simp only [second,pair_eq,Offer.second,Grid.cross,Grid.star]

def accept (p : Offer) (e : ℚ) : Bool :=
  p.fitsBox e && decide (|1-dot p.grid p.q p.g| ≤ e) &&
  (first p).bounded p.depth p.grid.s p.grid.d e &&
  (second p).bounded p.depth p.grid.s p.grid.d e

def massQ (p : Offer) := p.u + dot p.grid p.g Offer.one - dot p.grid p.q (first p)

theorem accept_eq (p : Offer) (e : ℚ) : accept p e = p.accept e := by
  simp only [accept,dot_eq,first_eq,second_eq,Offer.accept]

theorem massQ_eq (p : Offer) : massQ p = p.massQ := by
  simp only [massQ,dot_eq,first_eq,Offer.massQ]

def verify (n : ℕ) (p : Offer) : Option ℚ :=
  let e := tolerance n
  if accept p e then
    let m := massQ p
    let y := Offer.dyadic n m
    if |y-m| + 46000000*e^2 < (1/2:ℚ)^n then some y else none
  else none

theorem verify_eq (n : ℕ) : verify n = Portable.verify n := by
  funext p
  simp only [verify,accept_eq,massQ_eq,Portable.verify,Offer.certify]

def read (n : ℕ) (l : List ℤ) : Option ℚ := (Codec.read l).bind (verify n)

theorem read_eq (n : ℕ) (l : List ℤ) : read n l = Rapid.Construct.checkTape n l := by
  rw [read,verify_eq]
  rfl

theorem accurate {n : ℕ} {l : List ℤ} {y : ℚ} (h : read n l = some y) :
    |(y:ℝ) - Exact.Short.answer| < (1/2:ℝ)^n := by
  rw [read_eq] at h
  exact Rapid.Construct.check_sound h

theorem complete (n : ℕ) :
    read n (Rapid.Construct.tape n) = some (Rapid.Construct.approximation n) := by
  rw [read_eq]
  exact Rapid.Construct.check_complete n

-- Closed checks at the cutoff, on both sides, and with a repeated knot.
example : scalar (1,[5]) = 0 := by decide +kernel
example : scalar (0,[7]) = 7 := by decide +kernel
example : scalar (-2,[0,0,1]) = 2 := by decide +kernel
example : sumPairs [(-1,[2]),(-2,[3])] [(0,[1])] = 8 := by decide +kernel
example : grouped [(-1,[2]),(-1,[3])] [(0,[1])] = [(-1,[0,5])] := by decide +kernel


/- Additional refinement. The two residuals add charts by multiplying
   denominators. A positive common rescaling may be removed at each sum.
   The proof treats every step of the actual tests, even for signed bounds
   or malformed input, without assuming that any test succeeds. -/
namespace Reduced

theorem row_nil (k : ℤ) : mul k [] = [] := rfl
theorem row_cons (k a : ℤ) (p : Row) : mul k (a::p) = k*a :: mul k p := rfl

theorem row_comp (j k : ℤ) (p : Row) : mul j (mul k p) = mul (j*k) p := by
  simp only [mul,List.map_map,Function.comp_def,mul_assoc]

theorem row_add (k : ℤ) (p q : Row) : mul k (add p q) = add (mul k p) (mul k q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q => simp only [row_cons,add,mul_add,ih]

theorem row_translate (j k : ℤ) (p : Row) :
    translate j (mul k p) = mul k (translate j p) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [row_cons,Portable.translate,Portable.translate,ih]
    simp only [comb,row_add,row_cons,row_nil,row_comp,mul_zero,mul_comm j k,mul_comm (1:ℤ) k]

theorem row_radius (h k : ℤ) (hk : 0 ≤ k) (p : Row) :
    radius h (mul k p) = k * radius h p := by
  induction p with
  | nil => simp only [row_nil,radius,mul_zero]
  | cons a p ih =>
    rw [row_cons,radius,radius,ih,abs_mul,abs_of_nonneg hk]
    ring

theorem scale_fits {k z w : ℤ} (hk : 0 ≤ k) (le : ∀ t, k*t ≤ w ↔ t ≤ z)
    (p : Row) (n : ℕ) (l r : ℤ) : fits (mul k p) w n l r = fits p z n l r := by
  induction n generalizing l r with
  | zero => simp only [fits,row_translate,row_radius _ k hk,le]
  | succ n ih => simp only [fits,row_translate,row_radius _ k hk,le,ih]

theorem scale_cons (k : ℤ) (p : Knot) (u : Sheet) :
    Chart.scaled k (p::u) = (p.1,mul k p.2)::Chart.scaled k u := rfl

theorem scale_active (k x : ℤ) (u : Sheet) :
    active x (Chart.scaled k u) = mul k (active x u) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    rw [scale_cons,active,active,ih]
    split <;> simp only [row_add]

theorem scale_after (k x r : ℤ) (u : Sheet) :
    after x r (Chart.scaled k u) = after x r u := by
  induction u with
  | nil => rfl
  | cons p u ih => simp only [scale_cons,after,ih]

theorem scale_fst (k : ℤ) (u : Sheet) :
    (Chart.scaled k u).map Prod.fst = u.map Prod.fst := by
  induction u with
  | nil => rfl
  | cons p u ih => simp only [scale_cons,List.map_cons,ih]

theorem scale_inspect {k z w : ℤ} (hk : 0 ≤ k) (le : ∀ t, k*t ≤ w ↔ t ≤ z)
    (u : Sheet) (n : ℕ) (l r : ℤ) : inspect n (Chart.scaled k u) l r w = inspect n u l r z := by
  simp only [inspect,scale_fst,scale_after,scale_active,scale_fits hk le]

theorem scale_one (u : Sheet) : Chart.scaled 1 u = u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    have h : mul 1 p.2 = p.2 := by simp [mul]
    rw [scale_cons,h,ih]

theorem scale_append (k : ℤ) (u v : Sheet) :
    Chart.scaled k (u++v) = Chart.scaled k u ++ Chart.scaled k v := by
  simp only [Chart.scaled,List.map_append]

theorem scale_comp (j k : ℤ) (u : Sheet) :
    Chart.scaled j (Chart.scaled k u) = Chart.scaled (j*k) u := by
  induction u with
  | nil => rfl
  | cons p u ih => simp only [scale_cons,row_comp,ih]

def Scales (a b : Chart) : Prop :=
  ∃ k : ℕ, 0 < k ∧ b.den = k*a.den ∧ b.list = Chart.scaled k a.list

theorem Scales.same (a : Chart) : Scales a a :=
  ⟨1,Nat.zero_lt_one,(one_mul _).symm, by rw [Nat.cast_one,scale_one]⟩

theorem Scales.trans {a b c : Chart} (h : Scales a b) (g : Scales b c) : Scales a c := by
  obtain ⟨i,hi,di,ui⟩ := h
  obtain ⟨j,hj,dj,uj⟩ := g
  exact ⟨j*i,Nat.mul_pos hj hi,by rw [dj,di,mul_assoc],by rw [uj,ui,scale_comp,Nat.cast_mul]⟩

theorem Scales.plus {a b c d : Chart} (h : Scales a b) (g : Scales c d) :
    Scales (a.plus c) (b.plus d) := by
  obtain ⟨i,hi,di,ui⟩ := h
  obtain ⟨j,hj,dj,uj⟩ := g
  refine ⟨i*j,Nat.mul_pos hi hj,?_,?_⟩
  · simp only [Chart.plus,di,dj]
    ring
  · simp only [Chart.plus,di,dj,ui,uj,scale_append,scale_comp,Nat.cast_mul]
    rw [show (j:ℤ)*c.den*i=(i:ℤ)*j*c.den by ring,
        show (i:ℤ)*a.den*j=(i:ℤ)*j*a.den by ring]

theorem Scales.sub_one {a b : Chart} (h : Scales a b) :
    Scales (a.sub Offer.one) (b.sub Offer.one) :=
  h.plus (Scales.same _)

theorem Scales.test {a b : Chart} (h : Scales a b) (n : ℕ) (l r : ℤ) (e : ℚ) :
    a.bounded n l r e = b.bounded n l r e := by
  obtain ⟨k,hk,hd,hl⟩ := h
  have K : 0 < (k:ℚ) := by exact_mod_cast hk
  have m (t : ℤ) : (k:ℤ)*t ≤ ⌊e*((k*a.den:ℕ):ℚ)⌋ ↔ t ≤ ⌊e*a.den⌋ := by
    rw [Int.le_floor,Int.le_floor]
    push_cast
    rw [mul_left_comm e (k:ℚ),mul_le_mul_iff_right₀ K]
  simp only [Chart.bounded,hd,hl]
  exact (scale_inspect (by positivity : 0 ≤ (k:ℤ)) m _ _ _ _).symm

theorem Scales.eval {a b : Chart} (h : Scales a b) : a.up.val = b.up.val := by
  obtain ⟨k,hk,hd,hl⟩ := h
  have K : (0:ℝ) < k := by exact_mod_cast hk
  funext x
  simp only [Chart.up,Rapid.Chart.val,hd,hl,Chart.scaled_eq,Rapid.Chart.lines_scaled,
    Int.cast_natCast,Nat.cast_mul,mul_div_mul_left _ _ K.ne']

theorem Scales.dot {a b : Chart} (h : Scales a b) (m : Grid) (q : Chart) :
    Offer.dot m q a = Offer.dot m q b := by
  apply Rat.cast_injective (α := ℝ)
  simp only [Offer.dot,Chart.sample_up,Grid.pair_up,Rapid.Chart.sample_ok,
    Rapid.Grid.pair,Rapid.Chart.unscaled_val,h.eval]

def sum (f g : Chart) : Chart :=
  let d := Nat.lcm f.den g.den
  ⟨d,Nat.lcm_pos f.pos g.pos,
   Chart.scaled (d/f.den:ℕ) f.list ++ Chart.scaled (d/g.den:ℕ) g.list⟩

theorem sum_rel (f g : Chart) : Scales (sum f g) (f.plus g) := by
  let k := Nat.gcd f.den g.den
  let d := Nat.lcm f.den g.den
  have H : k*d=f.den*g.den := Nat.gcd_mul_lcm _ _
  have x : k*(d/f.den)=g.den := by
    apply Nat.mul_right_cancel f.pos
    rw [mul_assoc,Nat.div_mul_cancel (Nat.dvd_lcm_left _ _),H,mul_comm]
  have y : k*(d/g.den)=f.den := by
    apply Nat.mul_right_cancel g.pos
    rw [mul_assoc,Nat.div_mul_cancel (Nat.dvd_lcm_right _ _),H]
  refine ⟨k,Nat.gcd_pos_of_pos_left _ f.pos,H.symm,?_⟩
  change Chart.scaled g.den f.list ++ Chart.scaled f.den g.list =
    Chart.scaled k (Chart.scaled (d/f.den:ℕ) f.list ++ Chart.scaled (d/g.den:ℕ) g.list)
  rw [scale_append,scale_comp,scale_comp,← Nat.cast_mul,← Nat.cast_mul,x,y]

def primal (p : Offer) :=
  (sum (Offer.weigh p.u p.g) (pair p.grid (p.grid.reverse p.g) (p.grid.whole p.g))).sub Offer.one

def adjoint (p : Offer) :=
  (sum (Offer.weigh p.u p.q)
    (sum (pair p.grid (p.grid.whole p.q) (p.grid.whole p.g))
         (pair p.grid (p.grid.reverse p.q) (p.grid.whole p.g)))).sub Offer.one

theorem primal_rel (p : Offer) : Scales (primal p) p.first := by
  rw [primal,pair_eq,Offer.first,Grid.cross]
  exact (sum_rel _ _).sub_one

theorem adjoint_rel (p : Offer) : Scales (adjoint p) p.second := by
  rw [adjoint,pair_eq,pair_eq,Offer.second,Grid.star,Grid.cross]
  exact ((sum_rel _ _).trans ((Scales.same _).plus (sum_rel _ _))).sub_one

def check (p : Offer) (e : ℚ) : Bool :=
  p.fitsBox e && decide (|1-Streaming.dot p.grid p.q p.g| ≤ e) &&
  (primal p).bounded p.depth p.grid.s p.grid.d e &&
  (adjoint p).bounded p.depth p.grid.s p.grid.d e

def charge (p : Offer) :=
  p.u + Streaming.dot p.grid p.g Offer.one - Streaming.dot p.grid p.q (primal p)

theorem check_eq (p : Offer) (e : ℚ) : check p e = p.accept e := by
  simp only [check,Offer.accept,dot_eq,(primal_rel p).test,(adjoint_rel p).test]

theorem charge_eq (p : Offer) : charge p = p.massQ := by
  simp only [charge,Offer.massQ,dot_eq,(primal_rel p).dot]

def certify (n : ℕ) (p : Offer) : Option ℚ :=
  let e := tolerance n
  if check p e then
    let m := charge p
    let y := Offer.dyadic n m
    if |y-m| + 46000000*e^2 < (1/2:ℚ)^n then some y else none
  else none

theorem certify_eq (n : ℕ) : certify n = Portable.verify n := by
  funext p
  simp only [certify,check_eq,charge_eq,Portable.verify,Offer.certify]

def reader (n : ℕ) (l : List ℤ) : Option ℚ := (Codec.read l).bind (certify n)

theorem reader_eq (n : ℕ) (l : List ℤ) : reader n l = Rapid.Construct.checkTape n l := by
  rw [reader,certify_eq]
  rfl

theorem accurate {n : ℕ} {l : List ℤ} {y : ℚ} (h : reader n l = some y) :
    |(y:ℝ) - Exact.Short.answer| < (1/2:ℝ)^n := by
  rw [reader_eq] at h
  exact Rapid.Construct.check_sound h

theorem complete (n : ℕ) :
    reader n (Rapid.Construct.tape n) = some (Rapid.Construct.approximation n) := by
  rw [reader_eq]
  exact Rapid.Construct.check_complete n

private def halfRow : Chart := ⟨2,by decide,[(0,[1])]⟩
example : (sum halfRow halfRow).den = 2 := by decide +kernel
example : (halfRow.plus halfRow).den = 4 := by decide +kernel
example : (sum halfRow halfRow).bounded 0 0 1 1 = true := by decide +kernel
example : (sum halfRow halfRow).bounded 0 0 1 (3/4) = false := by decide +kernel

end Reduced

end Ruler170.Streaming
#check @Ruler170.Streaming.read_eq
#check @Ruler170.Streaming.accurate
#check @Ruler170.Streaming.complete
#print axioms Ruler170.Streaming.grouped_eq
#print axioms Ruler170.Streaming.scalar_eq
#print axioms Ruler170.Streaming.sumPairs_eq
#print axioms Ruler170.Streaming.atZero_eq
#print axioms Ruler170.Streaming.read_eq
#print axioms Ruler170.Streaming.accurate
#print axioms Ruler170.Streaming.complete

#check @Ruler170.Streaming.Reduced.reader_eq
#print axioms Ruler170.Streaming.Reduced.sum_rel
#print axioms Ruler170.Streaming.Reduced.Scales.test
#print axioms Ruler170.Streaming.Reduced.reader_eq
#print axioms Ruler170.Streaming.Reduced.accurate
#print axioms Ruler170.Streaming.Reduced.complete
