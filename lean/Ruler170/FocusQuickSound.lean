module

public import Ruler170.FocusQuickSide

/-! Aceptar la evaluación directa implica aceptar la comprobación original `Move.link`. -/

@[expose] public section
namespace Ruler170.Focus.Lite.Quick

attribute [local irreducible] spread viewMask S twice

/-! ### Una fila -/

theorem split_eq (m n : ℕ) : Int.subNatNat m n = (m:ℤ)-n := Int.subNatNat_eq_coe

theorem R_eq : R = ((100000000000000:ℕ):ℤ) := by decide

theorem share_eq (p n : ℕ) : share p n = ((p:ℤ)-n)/R := by
  rw [share,split_eq,R_eq]
  exact floor_sub p n (show 0 < 100000000000000 by decide)

theorem select_eq (z l : ℤ) :
    select z l = z*(Int.toNat l:ℤ)-(z+1)*(Int.toNat (Int.neg l):ℤ) := by
  change _ = z*(Int.toNat l:ℤ)-(z+1)*(Int.toNat (-l):ℤ)
  rw [select]
  split
  next h =>
    rw [Int.toNat_of_nonneg h,Int.toNat_eq_zero.mpr (by omega),Int.natCast_zero,mul_zero,sub_zero]
  next h =>
    rw [Int.toNat_eq_zero.mpr (by omega),Int.toNat_of_nonneg (by omega),Int.natCast_zero,mul_zero]
    ring

/-- El original y la evaluación directa leen lo mismo: los tonos hasta 80 y las ventanas cortas. -/
structure Mirrors (D : Desk) (Z : Zones) (F : Books) : Prop where
  zones : ∀ k ≤ 80, D.A k = atlas Z k
  notes : ∀ w, short w = true → D.l w = F (key w)

/-- Las cargas del objetivo que una fila debe pagar. -/
structure Owes (o : Claim) (V U K W G L : ℕ) (p n q t : Steps) : Prop where
  valid : o.valid = true
  main : ∀ a n w x, o.mainCheck a n w x = a.paid n (w.charged x)
  left : Load o.left V U K
  right : Load o.right W G L
  gates : Scales o.gates p n q t

/-- Las cinco condiciones de una fila. -/
theorem test_of {A : Atlas} {d : Ledger} {o : Claim} {f : Row} (hv : o.valid = true)
    (hm : f.modes.all (Mode.ok A) = true) (hi : f.items.all (Item.check d) = true)
    (h : o.mainCheck ((Tile.collect Mode.left f.modes).add o.left) f.first
      ((Pair.collect Item.code f.items).both o.gates).left f.l = true)
    (h' : ((Tile.collect Mode.right f.modes).add o.right).paid f.other
      (((Pair.collect Item.code f.items).both o.gates).right.charged f.r) = true) :
    f.test A d o = true := by
  rw [Row.test,hv,hm,hi,h,h']
  rfl

theorem credit_start (l r : ℤ) :
    ((Nat.add (Nat.mul 156101782110329 (Int.toNat l)) (Nat.mul 43677663780209 (Int.toNat r)) : ℕ):ℤ)-
      (Nat.add (Nat.mul 156101782110330 (Int.toNat (Int.neg l)))
        (Nat.mul 43677663780210 (Int.toNat (Int.neg r))) : ℕ) =
      select principal l+select remainder r := by
  rw [select_eq,select_eq,principal,remainder]
  simp only [Nat.add_eq,Nat.mul_eq]
  push_cast
  ring

theorem row_spec {D : Desk} {Z : Zones} {F : Books} (H : Mirrors D Z F) {c : ℤ → Bool}
    {s : Packet.Sheet} {o : Claim} {V U K W G L : ℕ} {p n q t : Steps}
    (O : Owes o V U K W G L p n q t) (h : row Z F c s V U K W G L p n q t = true) :
    c (s.unpack.bid D.A D.l) = true ∧ s.unpack.test D.A D.l o = true := by
  obtain ⟨x,y,l,r,a,b⟩ := s
  obtain ⟨ha,h⟩ := (need_iff (Nat.beq a 0) _).mp h
  obtain ⟨hb,h⟩ := (need_iff (Nat.beq b 0) _).mp h
  have ha : a = 0 := Nat.eq_of_beq_eq_true ha
  have hb : b = 0 := Nat.eq_of_beq_eq_true hb
  subst a b
  obtain ⟨V',U',K',W',G',L',P,N,e,m1,m2,m3,m4⟩ :=
    loop_spec H.zones _ _ _ _ _ _ _ _ _ _ O.left O.right (by rw [sub_self]) h
  obtain ⟨p',n',q',t',A,B,e,i1,i2,i3⟩ := items_spec H.notes _ _ O.gates (credit_start l r) e
  obtain ⟨s1,e⟩ := (need_iff (side V' U' K' p' n' _ _) _).mp e
  obtain ⟨s2,e⟩ := (need_iff (side W' G' L' q' t' _ _) _).mp e
  rw [field_zero] at i1 i2 i3 m1 m2 m3 m4
  constructor
  · have v : Int.add (Int.subNatNat P N) (share A B) =
        Row.bid D.A D.l (Packet.Sheet.unpack ⟨x,y,l,r,0,0⟩) := by
      rw [split_eq,share_eq,i2,m3,add_zero]
      change _ = Mode.credit D.A _+(select principal l+select remainder r+Item.credit D.l _)/R
      rw [add_comm (select principal l+select remainder r)]
      rfl
    rw [← v]
    exact e
  · have f1 := side_spec m1 i1.1 s1
    have f2 := side_spec m2 i1.2 s2
    exact test_of O.valid m4 i3 ((O.main _ _ _ _).trans f1) f2

/-! ### Lecturas de un paso -/

theorem tone_spec {k : ℕ} {c : ℕ → ℕ → ℕ → Bool} (h : tone k c = true) :
    k ≤ 80 ∧ ∃ x y tax up down den, Tone (atCol k) x y tax up down den ∧ c x y tax = true :=
  seek_spec h

theorem natural_spec {x : ℤ} {c : ℕ → Bool} (h : natural x c = true) :
    ∃ n : ℕ, x = n ∧ c n = true := by
  cases x with
  | ofNat n => exact ⟨n,rfl,h⟩
  | negSucc n => cases h

theorem moved_spec {v : Vec} {c : ℕ → ℕ → Bool} (h : moved v c = true) :
    ∃ x y : ℕ, v = ⟨(x:ℤ)-R,(y:ℤ)-R⟩ ∧ c x y = true := by
  obtain ⟨x,a,h⟩ := natural_spec h
  obtain ⟨y,b,h⟩ := natural_spec h
  refine ⟨x,y,?_,h⟩
  have a : v.x+R = x := a
  have b : v.y+R = y := b
  rw [← a,← b,add_sub_cancel_right,add_sub_cancel_right]

theorem cell_form (w : Cell) : ∃ l h p q r s, w = .mk l h p q r s := by
  obtain ⟨l,h,p,q,r,s⟩ := w
  exact ⟨l,h,p,q,r,s,rfl⟩

theorem beq_false {i k : ℕ} (h : i ≠ k) : Nat.beq i k = false := by
  cases e : Nat.beq i k with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

/-- Escribir la misma zona en los dos lados conserva la correspondencia. -/
theorem Mirrors.put {D : Desk} {Z : Zones} {F : Books} (H : Mirrors D Z F) {k : ℕ} {w : Zone} {c : Cell}
    (e : w = zone c) : Mirrors ⟨News.write D.A k w,D.l⟩ (put Z k c) F := by
  refine ⟨fun i hi ↦ ?_,H.notes⟩
  rw [atlas]
  change (if i = k then w else D.A i) = zone (@Bool.rec (fun _ ↦ Cell) (Z i) c (Nat.beq i k))
  by_cases a : i = k
  · subst i
    rw [ite_eq_left rfl,Nat.beq_refl,e]
  · rw [ite_eq_right a,beq_false a]
    exact H.zones i hi

/-- Las ventanas cortas tienen códigos distintos. -/
theorem key_inj {v w : Win} (hv : short v = true) (hw : short w = true) (h : key v = key w) : v = w := by
  have up {i j : ℕ} (h : short (.up i j) = true) : i ≤ j ∧ j ≤ 4000 := by
    have a := (need_iff (Nat.ble i j) _).mp h
    exact ⟨Nat.ble_eq.mp a.1,Nat.ble_eq.mp a.2⟩
  have low {i : ℕ} (h : short (.low i) = true) : i ≤ 4000 := Nat.ble_eq.mp h
  have tail {i : ℕ} (h : short (.tail i) = true) : i ≤ 4000 := Nat.ble_eq.mp h
  cases v with
  | low i =>
    have a := low hv
    cases w with
    | low j => rw [key_low,key_low] at h; rw [h]
    | up j k => rw [key_low,key_up] at h; omega
    | tail j => rw [key_low,key_tail] at h; omega
  | up i j =>
    have a := up hv
    cases w with
    | low k => rw [key_up,key_low] at h; have := low hw; omega
    | up k m =>
      have b := up hw
      rw [key_up,key_up] at h
      obtain rfl : i = k := by omega
      obtain rfl : j = m := by omega
      rfl
    | tail k => rw [key_up,key_tail] at h; have := tail hw; omega
  | tail i =>
    have a := tail hv
    cases w with
    | low j => rw [key_tail,key_low] at h; have := low hw; omega
    | up j k => rw [key_tail,key_up] at h; omega
    | tail j => rw [key_tail,key_tail] at h; obtain rfl : i = j := by omega
                rfl

theorem note_eq {l : Ledger} {F : Books} {w : Win} (hw : short w = true)
    (H : ∀ v, short v = true → l v = F (key v)) (d : ℤ) (v : Win) (hv : short v = true) :
    (if v = w then d else l v) = note F (key w) d (key v) := by
  change _ = @Bool.rec (fun _ ↦ ℤ) (F (key v)) d (Nat.beq (key v) (key w))
  by_cases a : v = w
  · subst v
    rw [ite_eq_left rfl,Nat.beq_refl]
  · rw [ite_eq_right a,beq_false fun e ↦ a (key_inj hv hw e)]
    exact H v hv

/-! ### Las cargas de cada objetivo -/

theorem lever_load {x tax : ℕ} {e : ℤ} (v : ℤ) (hx : x ≤ twice) (ht : (tax:ℤ) = e) :
    Load (Tile.atom x v e) (lever v x) v.natAbs (Nat.mul v.natAbs tax) := by
  obtain ⟨a,b⟩ := parts v
  have n : ((v.natAbs:ℕ):ℤ) = |v| := Int.natCast_natAbs v
  refine ⟨?_,?_,?_⟩
  · have u : (pad:ℤ) = (S:ℤ)*(spread 1003:ℤ) := Int.natCast_mul _ _
    have w : (twice:ℤ) = 2*(S:ℤ)*(spread 1003:ℤ) := by
      rw [twice_eq]
      push_cast
      rfl
    have q : ((Nat.sub twice x:ℕ):ℤ) = 2*(S:ℤ)*(spread 1003:ℤ)-x := by
      rw [Nat.sub_eq,Int.natCast_sub hx,w]
    change v*((x:ℤ)-pad) = ((Nat.add (Nat.mul _ x) (Nat.mul _ (Nat.sub twice x)):ℕ):ℤ)-_
    rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,q,u,n,← b]
    generalize (Int.toNat v:ℤ) = g at a ⊢
    generalize (Int.toNat (Int.neg v):ℤ) = h at a ⊢
    rw [← a]
    ring
  · change (v.natAbs:ℤ)*(2*(S:ℤ)) = 2*(S:ℤ)*(v.natAbs:ℕ)
    ring
  · change (v.natAbs:ℤ)*e = ((v.natAbs*tax:ℕ):ℤ)
    rw [Int.natCast_mul,ht]

theorem back_up {k x y tax up down den : ℕ} (T : Tone (atCol k) x y tax up down den) :
    Load ((atCol k).back R) (Nat.mul 100000000000000 x) 100000000000000 (Nat.mul 100000000000000 tax) := by
  have h := lever_load R T.boundX T.cost
  have e : lever R x = Nat.mul 100000000000000 x := by
    rw [lever,show Int.toNat R = 100000000000000 by decide,show Int.toNat (Int.neg R) = 0 by decide]
    rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.zero_mul,Nat.add_zero]
  rw [e,show Int.natAbs R = 100000000000000 by decide,T.cos] at h
  rw [Col.back,T.cos]
  exact h

theorem back_down {k x y tax up down den : ℕ} (T : Tone (atCol k) x y tax up down den) :
    Load ((atCol k).back (-R)) (Nat.mul 100000000000000 (Nat.sub twice x)) 100000000000000
      (Nat.mul 100000000000000 tax) := by
  have h := lever_load (-R) T.boundX T.cost
  have e : lever (-R) x = Nat.mul 100000000000000 (Nat.sub twice x) := by
    rw [lever,show Int.toNat (-R) = 0 by decide,show Int.toNat (Int.neg (-R)) = 100000000000000 by decide]
    rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.zero_mul,Nat.zero_add]
  rw [e,show Int.natAbs (-R) = 100000000000000 by decide,T.cos] at h
  rw [Col.back,T.cos]
  exact h

theorem front_load {k x y tax up down den : ℕ} (T : Tone (atCol k) x y tax up down den) (v : Vec) :
    Load ((atCol k).front v.x v.y) (Nat.add (lever v.x x) (lever v.y y))
      (Nat.add (Int.natAbs v.x) (Int.natAbs v.y))
      (Nat.mul (Nat.add (Int.natAbs v.x) (Int.natAbs v.y)) tax) := by
  have h := (lever_load v.x T.boundX T.cost).add (lever_load v.y T.boundY T.cost)
  rw [Col.front,← T.cos,← T.sin,Nat.add_eq,Nat.add_eq,Nat.mul_eq,Nat.add_mul]
  exact h

theorem Scales.none : Scales .zero .nil .nil .nil .nil := ⟨Ladder.none,Ladder.none⟩

theorem join_fixed (a : Lite.Steps) : a.join (Lite.Steps.fixed 0) = a := by
  rw [join_comm,fixed_join]

theorem one_up {i : ℕ} (h : i ≤ 4000) :
    Ladder (Lite.Steps.prefixCode i R) (.cons 100000000000000 i .nil) .nil :=
  (Ladder.none.up h 100000000000000).of_eq (by rw [join_fixed,R_eq])

theorem one_gap {i j : ℕ} (h : i ≤ 4000) (h' : j ≤ 4000) :
    Ladder (Lite.Steps.interval i j (-R)) (.cons 100000000000000 i .nil) (.cons 100000000000000 j .nil) :=
  ((one_up h).down h' 100000000000000).of_eq (by rw [Lite.Steps.interval,neg_neg,R_eq])

/-! ### Un paso -/

/-- El original acepta el paso y los estados siguen correspondiéndose. -/
def Follows (m : Move) (D : Desk) (c : State) : Prop :=
  m.ok D = true ∧ ∃ Z F, c Z F = true ∧ Mirrors (m.apply D) Z F

theorem move_of {D : Desk} {Z : Zones} {F : Books} (H : Mirrors D Z F) {a : News} {s : Packet.Sheet}
    {V U K W G L : ℕ} {p n q t : Steps} (O : Owes a.target V U K W G L p n q t)
    (same : ∀ x, a.accept D.A x = a.accept (atlas Z) x)
    (h : row Z F (agrees Z a) s V U K W G L p n q t = true) : (Move.mk a s).ok D = true := by
  obtain ⟨x,y⟩ := row_spec H O h
  have x : a.accept D.A (s.unpack.bid D.A D.l) = true := (same _).trans x
  rw [Move.ok,x,y]
  rfl

theorem inner_spec {c : State} {Z : Zones} {F : Books} {s : Packet.Sheet} {k : ℕ} {d : ℤ} {D : Desk}
    (H : Mirrors D Z F) (h : inner c Z F s k d = true) : Follows ⟨.inner k d,s⟩ D c := by
  obtain ⟨hk,x,y,tax,up,down,den,T,h⟩ := tone_spec h
  obtain ⟨e,rfl,h⟩ := natural_spec h
  obtain ⟨r,h⟩ := (need_iff (row _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).mp h
  obtain ⟨l,h',p,q,r',s',z⟩ := cell_form (Z k)
  rw [z] at h
  refine ⟨move_of H ⟨rfl,fun _ _ _ _ ↦ rfl,Load.zero,back_up T,Scales.none⟩ (fun _ ↦ rfl) r,
    _,_,h,H.put ?_⟩
  rw [H.zones k hk,atlas,z]
  rfl

theorem outer_spec {c : State} {Z : Zones} {F : Books} {s : Packet.Sheet} {k : ℕ} {d : ℤ} {D : Desk}
    (H : Mirrors D Z F) (h : outer c Z F s k d = true) : Follows ⟨.outer k d,s⟩ D c := by
  obtain ⟨hk,x,y,tax,up,down,den,T,h⟩ := tone_spec h
  obtain ⟨e,rfl,h⟩ := natural_spec h
  obtain ⟨r,h⟩ := (need_iff (row _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).mp h
  obtain ⟨l,h',p,q,r',s',z⟩ := cell_form (Z k)
  rw [z] at h
  refine ⟨move_of H ⟨rfl,fun _ _ _ _ ↦ rfl,Load.zero,back_down T,Scales.none⟩ (fun _ ↦ rfl) r,
    _,_,h,H.put ?_⟩
  rw [H.zones k hk,atlas,z]
  rfl

theorem cut_spec {Z : Zones} {k : ℕ} {s : Slice} {c : Zones → Bool} (h : cut k s Z c = true) :
    ∃ e, s.result (zone (Z k)) = zone e ∧ c (put Z k e) = true := by
  obtain ⟨l,h',p,q,r,s',z⟩ := cell_form (Z k)
  rw [cut,z] at h
  rw [z]
  cases s with
  | left v =>
    obtain ⟨x,y,e,h1⟩ := moved_spec h
    rw [e]
    exact ⟨_,rfl,h1⟩
  | right v =>
    obtain ⟨x,y,e,h1⟩ := moved_spec h
    rw [e]
    exact ⟨_,rfl,h1⟩
  | both v w =>
    obtain ⟨x,y,e,h1⟩ := moved_spec h
    obtain ⟨a,b,e',h2⟩ := moved_spec h1
    rw [e,e']
    exact ⟨_,rfl,h2⟩
  | void => exact ⟨_,rfl,h⟩

theorem ray_spec {c : State} {Z : Zones} {F : Books} {s : Packet.Sheet} {k : ℕ} {v : Vec} {s' : Slice}
    {D : Desk} (H : Mirrors D Z F) (h : ray c Z F s k v s' = true) : Follows ⟨.ray k v s',s⟩ D c := by
  obtain ⟨hk,x,y,tax,up,down,den,T,h⟩ := tone_spec h
  obtain ⟨r,h⟩ := (need_iff (row _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).mp h
  obtain ⟨e,z,h⟩ := cut_spec h
  have a : D.A k = zone (Z k) := H.zones k hk
  refine ⟨move_of H ⟨rfl,fun _ _ _ _ ↦ rfl,front_load T v,Load.zero,Scales.none⟩ (fun x ↦ ?_) r,
    _,_,h,H.put ?_⟩
  · change s'.check (D.A k) v x = s'.check (zone (Z k)) v x
    rw [a]
  · rw [a]
    exact z

theorem entry_spec {c : State} {Z : Zones} {F : Books} {s : Packet.Sheet} {w : Win} {d : ℤ}
    {D : Desk} (H : Mirrors D Z F) (h : entry c Z F s w d = true) : Follows ⟨.entry w d,s⟩ D c := by
  obtain ⟨hw,h⟩ := (need_iff (short w) _).mp h
  obtain ⟨r,h⟩ := (need_iff _ (c _ _)).mp h
  refine ⟨?_,_,_,h,H.zones,note_eq hw H.notes d⟩
  cases w with
  | low i =>
    exact move_of H ⟨rfl,fun _ _ _ _ ↦ rfl,Load.zero,Load.zero,
      ⟨one_up (Nat.ble_eq.mp hw),Ladder.none⟩⟩ (fun _ ↦ rfl) r
  | up i j =>
    obtain ⟨a,b⟩ := (need_iff (Nat.ble i j) _).mp hw
    have a := Nat.ble_eq.mp a
    have b := Nat.ble_eq.mp b
    exact move_of H ⟨decide_eq_true a,fun _ _ _ _ ↦ rfl,Load.zero,Load.zero,
      ⟨one_gap (a.trans b) b,Ladder.none⟩⟩ (fun _ ↦ rfl) r
  | tail i =>
    have a := Nat.ble_eq.mp hw
    exact move_of H ⟨decide_eq_true a,fun _ _ _ _ ↦ rfl,Load.zero,Load.zero,
      ⟨Ladder.none,one_gap a (le_refl 4000)⟩⟩ (fun _ ↦ rfl) r

theorem shut_spec {c : State} {Z : Zones} {F : Books} {s : Packet.Sheet} {D : Desk}
    (H : Mirrors D Z F) (h : shut c Z F s = true) : Follows ⟨.void,s⟩ D c := by
  obtain ⟨r,h⟩ := (need_iff (plain _ _ _ _ _ _ _ _) _).mp h
  obtain ⟨l,h',p,q,r',s',z⟩ := cell_form (Z 1)
  rw [z] at h
  refine ⟨move_of H ⟨rfl,fun _ _ _ _ ↦ rfl,Load.zero,Load.zero,Scales.none⟩ (fun _ ↦ rfl) r,
    _,_,h,H.put ?_⟩
  rw [H.zones 1 (by decide),atlas,z]
  rfl

theorem step_spec {m : Move} {c : State} {Z : Zones} {F : Books} {D : Desk}
    (H : Mirrors D Z F) (h : step m c Z F = true) : Follows m D c := by
  obtain ⟨a,s⟩ := m
  cases a with
  | inner k d => exact inner_spec H h
  | outer k d => exact outer_spec H h
  | ray k v s' => exact ray_spec H h
  | entry w d => exact entry_spec H h
  | void => exact shut_spec H h

/-! ### Final y principio -/

theorem equal_spec {a b : Cell} (h : equal a b = true) : a = b := by
  obtain ⟨l,i,p,q,r,s⟩ := a
  obtain ⟨l',i',p',q',r',s'⟩ := b
  obtain ⟨h1,h⟩ := (need_iff (Nat.beq l l') _).mp h
  obtain ⟨h2,h⟩ := (need_iff (Nat.beq i i') _).mp h
  obtain ⟨h3,h⟩ := (need_iff (Nat.beq p p') _).mp h
  obtain ⟨h4,h⟩ := (need_iff (Nat.beq q q') _).mp h
  obtain ⟨h5,h6⟩ := (need_iff (Nat.beq r r') _).mp h
  rw [Nat.eq_of_beq_eq_true h1,Nat.eq_of_beq_eq_true h2,Nat.eq_of_beq_eq_true h3,
    Nat.eq_of_beq_eq_true h4,Nat.eq_of_beq_eq_true h5,Nat.eq_of_beq_eq_true h6]

theorem alike_spec {Z Y : Zones} {n : ℕ} (h : alike Z Y n = true) : ∀ i < n, Z i = Y i := by
  induction n with
  | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    obtain ⟨a,b⟩ := (need_iff (equal (Z n) (Y n)) _).mp h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|h
    · exact ih b i h
    · rw [h]
      exact equal_spec a

/-- Las zonas leídas del código son las de la página. -/
theorem cells_eq (p : Page) (i : ℕ) : zone (cells p.code i) = p.entries i := by
  cases i with
  | zero =>
    rw [Page.entries,ite_eq_left rfl]
    change zone (.mk 0 200000000000000 100000000000000 100000000000000 100000000000000 100000000000000) = freeZone
    decide
  | succ i =>
    rw [Page.entries,ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    rfl

theorem noted_spec {F : Books} {l : Ledger} (H : ∀ w, short w = true → l w = F (key w))
    {L : List Fact} (h : noted F L = true) : L.all (fun a ↦ decide (a.value ≤ l a.w)) = true := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨w,v⟩ := a
    obtain ⟨a,h⟩ := (need_iff (short w) _).mp h
    obtain ⟨b,h⟩ := (need_iff (decide (v ≤ F (key w))) _).mp h
    rw [List.all_cons,ih h,H w a,b]
    rfl

theorem finish_spec {p : Page} {Z : Zones} {F : Books} {D : Desk} (H : Mirrors D Z F)
    (h : finish p Z F = true) : p.matches D = true := by
  obtain ⟨u,L⟩ := p
  obtain ⟨a,b⟩ := (need_iff (alike Z (cells u) 81) _).mp h
  rw [Page.matches,noted_spec H.notes b,Bool.and_true,List.all_eq_true]
  intro i hi
  have hi := List.mem_range.mp hi
  have e : D.A i = Page.entries ⟨u,L⟩ i := by
    rw [H.zones i (by omega),atlas,alike_spec a i hi]
    exact cells_eq ⟨u,L⟩ i
  rw [e]
  exact decide_eq_true ⟨rfl,rfl,rfl,rfl⟩

theorem replay_spec {p : Page} {L : List Move} {Z : Zones} {F : Books} {D : Desk}
    (H : Mirrors D Z F) (h : replay p L Z F = true) : Move.replay p.matches L D = true := by
  induction L generalizing Z F D with
  | nil => exact finish_spec H h
  | cons m L ih =>
    obtain ⟨a,Z',F',b,H'⟩ := step_spec H h
    rw [Move.replay,a,ih H' b]
    rfl

theorem listed_spec {L : List Fact} (h : listed L = true) :
    ∀ w, short w = true → Lite.books L w = books L (key w) := by
  induction L with
  | nil => exact fun _ _ ↦ rfl
  | cons a L ih =>
    obtain ⟨w,v⟩ := a
    obtain ⟨b,h⟩ := (need_iff (short w) _).mp h
    exact note_eq b (ih h) v

/-- Lo que acepta la evaluación directa lo acepta la comprobación original. -/
theorem link_spec {a b : Page} {L : List Move} (h : link a b L = true) : Move.link a b L = true := by
  obtain ⟨u,l⟩ := a
  obtain ⟨n,h⟩ := (need_iff (listed l) _).mp h
  refine replay_spec ⟨fun k hk ↦ ?_,listed_spec n⟩ h
  change (if k < 81 then Page.entries ⟨u,l⟩ k else freeZone) = zone (cells u k)
  rw [ite_eq_left (by omega)]
  exact (cells_eq ⟨u,l⟩ k).symm

end Ruler170.Focus.Lite.Quick
