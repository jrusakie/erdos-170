module

public import Ruler170.FocusQuick
public import Ruler170.FocusIdent

@[expose] public section
namespace Ruler170.Focus.Lite.Quick

/-! ### Ramas -/

theorem need_iff (t x : Bool) : (@Bool.rec (fun _ ↦ Bool) false x t = true) ↔ t = true ∧ x = true := by
  cases t <;> simp

theorem pick_eq {α : Type} (t : Bool) (x y : α) :
    @Bool.rec (fun _ ↦ α) y x t = if t = true then x else y := by
  cases t <;> rfl

/-- Separa las dos ramas. Se usa con `rw`, que no despliega la condición. -/
theorem pick_iff (t x y : Bool) : (@Bool.rec (fun _ ↦ Bool) y x t = true) ↔
    (t = true ∧ x = true) ∨ (t = false ∧ y = true) := by
  cases t <;> simp

theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : ¬ a ≤ b := by
  intro z
  rw [Nat.ble_eq.mpr z] at h
  cases h

theorem gap_eq (a b : ℕ) : (gap a b : ℤ) = |(a:ℤ)-b| := by
  rw [gap]
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (by omega)]
    simp only [Nat.add_eq,Nat.sub_eq]
    omega
  · rw [abs_of_nonneg (by omega)]
    simp only [Nat.add_eq,Nat.sub_eq]
    omega

theorem div_eq (a b : ℕ) : Nat.div a b = a/b := rfl
theorem mod_eq (a b : ℕ) : Nat.mod a b = a%b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

/-! ### Divisiones por defecto escritas con naturales -/

theorem Nat.cast_div_floor {x y m : ℕ} (l : y ≤ x) :
    (((x-y)/m : ℕ) : ℤ)-((0 : ℕ) : ℤ) = ((x:ℤ)-y)/m := by
  rw [Int.natCast_ediv,Int.natCast_sub l]
  simp

theorem floor_sub (x y : ℕ) {m : ℕ} (h : 0 < m) :
    (((x-y)/m : ℕ) : ℤ)-(((y-x+(m-1))/m : ℕ) : ℤ) = ((x:ℤ)-y)/m := by
  rcases le_total y x with l|l
  · have a : y-x+(m-1) = m-1 := by omega
    have b : (m-1)/m = 0 := Nat.div_eq_of_lt (by omega)
    rw [a,b,Nat.cast_div_floor l]
  · have a : x-y = 0 := by omega
    rw [a,Nat.zero_div]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
    have b : x+n-x = n := by omega
    rw [b]
    have c := Nat.div_add_mod (n+(m-1)) m
    have d := Nat.mod_lt (n+(m-1)) h
    set q := (n+(m-1))/m
    set r := (n+(m-1))%m
    have e : ((x:ℤ)-((x+n : ℕ):ℤ))/m = -(q:ℤ) := by
      rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast h)]
      constructor
      · push_cast
        nlinarith [show (m:ℤ)*q+r = n+(m-1) by zify [h] at c ⊢; exact_mod_cast c]
      · push_cast
        nlinarith [show (m:ℤ)*q+r = n+(m-1) by zify [h] at c ⊢; exact_mod_cast c,
          show (r:ℤ) < m by exact_mod_cast d]
    rw [e]
    simp

/-- `-⌈n/m⌉`. -/
theorem floor_neg (n : ℕ) {m : ℕ} (h : 0 < m) :
    -(((n+m-1)/m : ℕ) : ℤ) = (-(n:ℤ))/m := by
  have e := floor_sub 0 n h
  rw [show n-0+(m-1) = n+m-1 by omega] at e
  simpa using e

/-! ### La tabla de tonos -/

/-- Lo que debe cumplir cada hoja respecto de su columna. -/
structure Tone (t : Col) (x y tax up down den : ℕ) : Prop where
  cos : x = t.x
  sin : y = t.y
  cost : (tax:ℤ) = t.tax
  rate : den = t.p*S
  high : (up:ℤ) = (-2*rim t-48000)*(D:ℤ)+(den:ℤ)
  low : (down:ℤ) = (2*rim t-48000)*(D:ℤ)+(den:ℤ)
  pos : 0 < den
  boundX : x ≤ twice
  boundY : y ≤ twice

instance (t : Col) (x y tax up down den : ℕ) : Decidable (Tone t x y tax up down den) :=
  decidable_of_iff (x = t.x ∧ y = t.y ∧ (tax:ℤ) = t.tax ∧ den = t.p*S ∧
    (up:ℤ) = (-2*rim t-48000)*(D:ℤ)+(den:ℤ) ∧ (down:ℤ) = (2*rim t-48000)*(D:ℤ)+(den:ℤ) ∧
    0 < den ∧ x ≤ twice ∧ y ≤ twice)
    ⟨fun ⟨a,b,c,d,e,f,g,h,i⟩ ↦ ⟨a,b,c,d,e,f,g,h,i⟩,fun ⟨a,b,c,d,e,f,g,h,i⟩ ↦ ⟨a,b,c,d,e,f,g,h,i⟩⟩

theorem seek_tone : (List.range 81).all (fun k ↦ seek k (fun x y tax up down den ↦
    decide (Tone (atCol k) x y tax up down den))) = true := by decide +kernel

/-- Una búsqueda que acepta ha llamado a la continuación con los datos del tono. -/
theorem seek_spec {k : ℕ} {c : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (h : seek k c = true) :
    k ≤ 80 ∧ ∃ x y tax up down den, Tone (atCol k) x y tax up down den ∧
      c x y tax up down den = true := by
  have a : k ≤ 80 := by
    rw [seek,need_iff,Nat.ble_eq] at h
    exact h.1
  refine ⟨a,?_⟩
  have b := List.all_eq_true.mp seek_tone k (List.mem_range.mpr (by omega))
  rw [seek,need_iff] at h b
  have G : ∀ (t : Bank) (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool),
      @Bank.rec (fun _ ↦ Bool) f (fun m _ _ l r ↦ @Bool.rec (fun _ ↦ Bool) r l (Nat.ble k m)) t = true →
      @Bank.rec (fun _ ↦ Bool) g (fun m _ _ l r ↦ @Bool.rec (fun _ ↦ Bool) r l (Nat.ble k m)) t = true →
      ∃ x y tax up down den, f x y tax up down den = true ∧ g x y tax up down den = true := by
    intro t f g p q
    induction t with
    | leaf x y tax up down den => exact ⟨x,y,tax,up,down,den,p,q⟩
    | node m l r il ir =>
      simp only [pick_eq] at p q il ir
      split at p
      next e => rw [ite_eq_left e] at q; exact il p q
      next e => rw [ite_eq_right e] at q; exact ir p q
  obtain ⟨x,y,tax,up,down,den,p,q⟩ := G bank
    (fun x y tax up down den ↦ decide (Tone (atCol k) x y tax up down den)) c b.2 h.2
  exact ⟨x,y,tax,up,down,den,of_decide_eq_true p,q⟩

/-! ### El precio de un modo -/

theorem refund_up {t : Col} {x y tax up down den : ℕ} (T : Tone t x y tax up down den) (e : ℕ) :
    refund t (e:ℤ) = ((e*up/den : ℕ):ℤ)-e := by
  have h : (den:ℤ) ≠ 0 := by exact_mod_cast T.pos.ne'
  have r : ((t.p:ℤ)*(S:ℤ)) = den := by rw [T.rate]; push_cast; ring
  have n : (-2*(e:ℤ)*rim t-48000*((e:ℤ).natAbs:ℤ))*(D:ℤ) = (e:ℤ)*up+(-(e:ℤ))*den := by
    rw [T.high,Int.natAbs_natCast]
    ring
  rw [refund,r,n,Int.add_mul_ediv_right _ _ h]
  push_cast
  ring

theorem refund_down {t : Col} {x y tax up down den : ℕ} (T : Tone t x y tax up down den) (e : ℕ) :
    refund t (-(e:ℤ)) = ((e*down/den : ℕ):ℤ)-e := by
  have h : (den:ℤ) ≠ 0 := by exact_mod_cast T.pos.ne'
  have r : ((t.p:ℤ)*(S:ℤ)) = den := by rw [T.rate]; push_cast; ring
  have n : (-2*(-(e:ℤ))*rim t-48000*((-(e:ℤ)).natAbs:ℤ))*(D:ℤ) = (e:ℤ)*down+(-(e:ℤ))*den := by
    rw [T.low,Int.natAbs_neg,Int.natAbs_natCast]
    ring
  rw [refund,r,n,Int.add_mul_ediv_right _ _ h]
  push_cast
  ring

/-- Lo que promete una lectura de modo: acepta y entrega el precio en dos partes. -/
def Pays (A : Atlas) (m : Mode) (c : Pay) : Prop :=
  ∃ p q : ℕ, c p q = true ∧ m.ok A = true ∧ (p:ℤ)-q = m.price A

theorem slow_spec {Z : Zones} {u : ℕ} {c : Pay} (h : slow Z u c = true) :
    Pays (atlas Z) (Packet.mode u) c := by
  rw [slow,need_iff] at h
  refine ⟨_,_,h.2,h.1,?_⟩
  have e : ∀ x : ℤ, ((x.toNat : ℕ):ℤ)-((Int.neg x).toNat : ℕ) = x := by
    intro x
    change ((x.toNat : ℕ):ℤ)-((-x).toNat : ℕ) = x
    omega
  exact e _

theorem flat_spec {A : Atlas} {k : ℕ} {v : Vec} {x y tax up down den a b e : ℕ} {c : Pay}
    (T : Tone (atCol k) x y tax up down den) (he : 0 < e)
    (ha : (a:ℤ) = |v.x|) (hb : (b:ℤ) = |v.y|)
    (h : flat c e (Nat.mul 4 e) a b up den = true) :
    Pays A ⟨k,v,(e:ℤ),none⟩ c := by
  refine ⟨_,_,h,?_,?_⟩
  · simp only [Mode.ok,decide_eq_true_eq]
    exact_mod_cast he
  simp only [Mode.price,disk,Vec.sq,Vec.dot,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,div_eq]
  rw [refund_up T e]
  have f := floor_neg (a*a+b*b) (m := 4*e) (by omega)
  have g : ((a*a+b*b : ℕ):ℤ) = v.x*v.x+v.y*v.y := by
    push_cast
    rw [ha,hb,abs_mul_abs_self,abs_mul_abs_self]
  rw [g] at f
  push_cast at f ⊢
  rw [← f]
  ring

/-- Producto de una cara desplazada en `R` con un vector desplazado en `2^63`. -/
theorem far_spec {p q a b m ee : ℕ} {P Q A B E : ℤ} (hp : (p:ℤ) = P+R) (hq : (q:ℤ) = Q+R)
    (ha : (a:ℤ) = A+2^63) (hb : (b:ℤ) = B+2^63) (hm : m = a+b) (he : (ee:ℤ) = E^2)
    (h : far p q a b m ee = true) :
    0 ≤ P*A+Q*B ∧ E^2*(P*P+Q*Q) ≤ (P*A+Q*B)^2 := by
  subst m
  rw [far,beyond,need_iff,Nat.ble_eq,Nat.ble_eq] at h
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq] at h
  obtain ⟨l,r⟩ := h
  have rr : (R:ℤ) = 100000000000000 := by decide
  rw [rr] at hp hq
  have n : 200000000000000*(p+q) ≤ p*p+q*q+20000000000000000000000000000 := by
    zify
    nlinarith [sq_nonneg ((p:ℤ)-100000000000000),sq_nonneg ((q:ℤ)-100000000000000)]
  have d : ((p*a+q*b+1844674407370955161600000000000000 : ℕ):ℤ)-
      ((9223372036854775808*(p+q)+100000000000000*(a+b) : ℕ):ℤ) = P*A+Q*B := by
    push_cast
    rw [hp,hq,ha,hb]
    ring
  refine ⟨by rw [← d]; exact sub_nonneg.mpr (by exact_mod_cast l),?_⟩
  have r' := Int.ofNat_le.mpr r
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub l,Int.natCast_sub n,d,he] at r'
  have s : ((p*p+q*q+20000000000000000000000000000 : ℕ):ℤ)-((200000000000000*(p+q) : ℕ):ℤ) = P*P+Q*Q := by
    push_cast
    rw [hp,hq]
    ring
  rw [s] at r'
  rw [sq (P*A+Q*B)]
  exact r'

theorem lens_spec {t : Col} {x y tax up down den : ℕ} (T : Tone t x y tax up down den)
    {c : Pay} {f e l : ℕ} {u v : ℕ} (hu : u = l*(e*100000000000000)) (hv : v = l*l*f)
    (h : lens c f down den u v = true) :
    ∃ p q : ℕ, c p q = true ∧ (p:ℤ)-q = endpoint (-(f:ℤ)) e l+refund t (-(f:ℤ)) := by
  refine ⟨_,_,h,?_⟩
  simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,div_eq]
  have a := floor_sub u v (m := 10000000000000000000000000000) (by decide)
  rw [show 10000000000000000000000000000-1 = 9999999999999999999999999999 by decide] at a
  have b : endpoint (-(f:ℤ)) e l = ((u:ℤ)-v)/(10000000000000000000000000000 : ℕ) := by
    rw [endpoint,show (R:ℤ)^2 = ((10000000000000000000000000000 : ℕ):ℤ) by decide,hu,hv]
    congr 1
    rw [show (R:ℤ) = 100000000000000 by decide]
    push_cast
    ring
  rw [b,← a,refund_down T f,Int.natCast_add,Int.natCast_add]
  ring

theorem cone_spec {A : Atlas} {k : ℕ} {v : Vec} {x y tax up down den a b e f l h p q r s : ℕ}
    {c : Pay} (T : Tone (atCol k) x y tax up down den) (z : A k = zone (.mk l h p q r s))
    (ha : (a:ℤ) = v.x+2^63) (hb : (b:ℤ) = v.y+2^63)
    (w : cone c a b e f down den l h p q r s = true) :
    Pays A ⟨k,v,-(f:ℤ),some (e:ℤ)⟩ c := by
  have z' : A k = ⟨(l:ℤ),(h:ℤ),⟨(p:ℤ)-R,(q:ℤ)-R⟩,⟨(r:ℤ)-R,(s:ℤ)-R⟩⟩ := z
  rw [cone,need_iff,need_iff,need_iff,Nat.ble_eq] at w
  obtain ⟨w1,w2,w3,w4⟩ := w
  have f1 := far_spec (P := (p:ℤ)-R) (Q := (q:ℤ)-R) (E := (e:ℤ)) (by ring) (by ring) ha hb rfl
    (by simp only [Nat.mul_eq]; push_cast; ring) w2
  have f2 := far_spec (P := (r:ℤ)-R) (Q := (s:ℤ)-R) (E := (e:ℤ)) (by ring) (by ring) ha hb rfl
    (by simp only [Nat.mul_eq]; push_cast; ring) w3
  have f3 : 0 < ((p:ℤ)-R)*((s:ℤ)-R)-((q:ℤ)-R)*((r:ℤ)-R) := by
    simp only [Nat.mul_eq,Nat.add_eq,Nat.succ_eq_add_one] at w1
    zify at w1
    rw [show (R:ℤ) = 100000000000000 by decide]
    linarith only [w1]
  have pr : Mode.price A ⟨k,v,-(f:ℤ),some (e:ℤ)⟩ =
      min (endpoint (-(f:ℤ)) e l) (endpoint (-(f:ℤ)) e h)+refund (atCol k) (-(f:ℤ)) := by
    simp only [Mode.price,z',radial,ite_eq_left (show -(f:ℤ) ≤ 0 by omega)]
  have good : Mode.ok A ⟨k,v,-(f:ℤ),some (e:ℤ)⟩ = true := by
    simp only [Mode.ok,z',Vec.slope,Vec.rays,Vec.cross,Vec.dot,Vec.sq,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq]
    exact Or.inr ⟨by omega,f3,f1.1,f2.1,f1.2,f2.2⟩
  rw [wide,least,pick_eq] at w4
  simp only [Nat.mul_eq,Nat.add_eq,Nat.ble_eq] at w4
  have low := lens_spec T (c := c) (f := f) (e := e) (l := l) rfl rfl
  have high := lens_spec T (c := c) (f := f) (e := e) (l := h) rfl rfl
  have mono (a b : ℤ) (i : a ≤ b) : a/(R:ℤ)^2 ≤ b/(R:ℤ)^2 :=
    Int.ediv_le_ediv (by decide) i
  have E (t : ℕ) : (t:ℤ)*((e:ℤ)*R+(-(f:ℤ))*t) =
      ((t*(e*100000000000000) : ℕ):ℤ)-((t*t*f : ℕ):ℤ) := by
    rw [show (R:ℤ) = 100000000000000 by decide]
    push_cast
    ring
  split at w4
  next i =>
    obtain ⟨P,N,j,k'⟩ := low w4
    refine ⟨P,N,j,good,?_⟩
    rw [pr,k',min_eq_left]
    rw [endpoint,endpoint,E,E]
    exact mono _ _ (by zify at i ⊢; linarith only [i])
  next i =>
    obtain ⟨P,N,j,k'⟩ := high w4
    refine ⟨P,N,j,good,?_⟩
    rw [pr,k',min_eq_right]
    rw [endpoint,endpoint,E,E]
    exact mono _ _ (by zify at i ⊢; linarith only [i])

theorem mode_spec {Z : Zones} {u k a b g d x y tax up down den : ℕ} {c : Pay}
    (T : Tone (atCol k) x y tax up down den) (hk : k = Packet.field u 0) (ha : a = Packet.field u 1)
    (hb : b = Packet.field u 2) (hg : g = Packet.field u 3) (hd : d = Packet.field u 4)
    (h : mode Z u k a b g d up down den c = true) : Pays (atlas Z) (Packet.mode u) c := by
  have M : Packet.mode u = ⟨k,⟨(a:ℤ)-2^63,(b:ℤ)-2^63⟩,(g:ℤ)-2^63,
      if d == 0 then none else some ((d:ℤ)-2^63)⟩ := by
    subst k a b g d
    rfl
  rw [mode,pick_eq] at h
  split at h
  next i =>
    have i' : d = 0 := Nat.eq_of_beq_eq_true i
    rw [need_iff,Nat.ble_eq] at h
    have j : 9223372036854775808 < g := h.1
    have e : (((g-9223372036854775808 : ℕ)):ℤ) = (g:ℤ)-2^63 := by
      rw [Int.natCast_sub j.le]
      norm_num
    have r := flat_spec (A := atlas Z) (v := ⟨(a:ℤ)-2^63,(b:ℤ)-2^63⟩) T (Nat.sub_pos_of_lt j)
      (by rw [gap_eq]; norm_num) (by rw [gap_eq]; norm_num) h.2
    rw [M,i']
    rw [e] at r
    exact r
  next i =>
    have i' : d ≠ 0 := fun e ↦ i (by rw [e]; rfl)
    rw [pick_eq] at h
    split at h
    · exact slow_spec h
    next j =>
      rw [Nat.ble_eq] at j
      rw [pick_eq] at h
      split at h
      swap
      · exact slow_spec h
      next l =>
        rw [Nat.ble_eq] at l
        have e : (((d-9223372036854775808 : ℕ)):ℤ) = (d:ℤ)-2^63 := by
          rw [Int.natCast_sub (not_le.mp j).le]
          norm_num
        have f : -(((9223372036854775808-g : ℕ)):ℤ) = (g:ℤ)-2^63 := by
          rw [Int.natCast_sub l]
          norm_num
        rw [M]
        have n : (d == 0) = false := by simpa using i'
        rw [n,← e,← f]
        generalize z : Z k = w at h
        cases w with
        | mk l h' p q r s =>
          exact cone_spec (A := atlas Z) (v := ⟨(a:ℤ)-2^63,(b:ℤ)-2^63⟩) T
            (by rw [atlas,z]) (by ring) (by ring) h

/-! ### Acumulación de los modos -/

attribute [local irreducible] spread viewMask

theorem twice_eq : twice = 2*S*spread 1003 := by
  have e : 2000000000000000000 = 2*S := by decide
  exact congrArg (fun x ↦ Nat.mul x (spread 1003)) e

attribute [local irreducible] twice S

/-- La muestra de un tono, su cota y su coste, con la muestra desplazada en `S·J·U`. -/
structure Load (t : Tile) (V U K : ℕ) : Prop where
  val : t.samples.val = (V:ℤ)-(S:ℤ)*(spread 1003:ℤ)*U
  lim : t.samples.lim = 2*(S:ℤ)*U
  cost : t.cost = K

theorem Load.zero : Load .zero 0 0 0 := by
  refine ⟨?_,?_,rfl⟩
  · change (0:ℤ)*(spread 1003:ℤ) = ((0:ℕ):ℤ)-(S:ℤ)*(spread 1003:ℤ)*((0:ℕ):ℤ)
    rw [Int.natCast_zero,zero_mul,mul_zero,sub_zero]
  · change (((0:ℤ).natAbs:ℕ):ℤ) = 2*(S:ℤ)*((0:ℕ):ℤ)
    rw [Int.natCast_zero,mul_zero]
    rfl

theorem Load.add {t t' : Tile} {V U K V' U' K' : ℕ} (h : Load t V U K) (h' : Load t' V' U' K') :
    Load (t.add t') (V+V') (U+U') (K+K') := by
  refine ⟨?_,?_,?_⟩
  · simp only [Tile.add,Word.add,h.val,h'.val]
    push_cast
    ring
  · simp only [Tile.add,Word.add,h.lim,h'.lim]
    push_cast
    ring
  · simp only [Tile.add,h.cost,h'.cost]
    push_cast
    ring

/-- Un átomo con el coeficiente opuesto al de la entrada desplazada. -/
theorem load_atom {t : Col} {a v x tax : ℕ} (hx : x ≤ twice) (ht : (tax:ℤ) = t.tax)
    (hv : v = gap a 9223372036854775808) :
    Load (Tile.atom x (-((a:ℤ)-2^63)) t.tax) (turn a v x) v (v*tax) := by
  have g := gap_eq a 9223372036854775808
  rw [← hv] at g
  have n : ((-((a:ℤ)-2^63)).natAbs:ℤ) = v := by
    rw [Int.natCast_natAbs,abs_neg,g]
    norm_num
  refine ⟨?_,?_,?_⟩
  · rw [turn,pick_eq]
    simp only [Tile.atom,raw,pad,Word.scale,Nat.mul_eq,Nat.ble_eq]
    split
    next i =>
      rw [abs_of_nonpos (by push_cast; omega)] at g
      push_cast at g ⊢
      rw [g]
      ring
    next i =>
      rw [abs_of_nonneg (by push_cast; omega)] at g
      have e : ((twice-x : ℕ):ℤ) = 2*(S:ℤ)*(spread 1003:ℤ)-x := by
        rw [Int.natCast_sub hx,twice_eq]
        push_cast
        ring
      have e' : ((v*Nat.sub twice x : ℕ):ℤ) = v*(2*(S:ℤ)*(spread 1003:ℤ)-x) := by
        rw [← e]
        exact Nat.cast_mul v (twice-x)
      rw [e']
      push_cast at g ⊢
      rw [g]
      ring
  · simp only [Tile.atom,raw,Word.scale,n]
    ring
  · simp only [Tile.atom,n,← ht]
    push_cast
    ring

theorem Tile.add_swap (a b c : Tile) : b.add (a.add c) = (a.add b).add c := by
  rcases a with ⟨⟨a1,a2⟩,a3⟩
  rcases b with ⟨⟨b1,b2⟩,b3⟩
  rcases c with ⟨⟨c1,c2⟩,c3⟩
  simp only [Tile.add,Word.add]
  congr 1
  · congr 1 <;> ring
  · ring

theorem load_left {m : Mode} {a b x y tax up down den : ℕ}
    (T : Tone (atCol m.k) x y tax up down den) (ha : m.v.x = (a:ℤ)-2^63) (hb : m.v.y = (b:ℤ)-2^63) :
    Load m.left (turn a (gap a 9223372036854775808) x+turn b (gap b 9223372036854775808) y)
      (gap a 9223372036854775808+gap b 9223372036854775808)
      ((gap a 9223372036854775808+gap b 9223372036854775808)*tax) := by
  have l := load_atom (t := atCol m.k) (a := a) T.boundX T.cost rfl
  have r := load_atom (t := atCol m.k) (a := b) T.boundY T.cost rfl
  rw [← ha,T.cos] at l
  rw [← hb,T.sin] at r
  have s := l.add r
  rw [Mode.left,Col.front,T.cos,T.sin,add_mul]
  exact s

theorem load_right {m : Mode} {g x y tax up down den : ℕ}
    (T : Tone (atCol m.k) x y tax up down den) (hg : m.c = (g:ℤ)-2^63) :
    Load m.right (turn g (gap g 9223372036854775808) x) (gap g 9223372036854775808)
      (gap g 9223372036854775808*tax) := by
  have l := load_atom (t := atCol m.k) (a := g) T.boundX T.cost rfl
  rw [← hg,T.cos] at l
  rw [Mode.right,Col.back,T.cos]
  exact l

/-- Lo acumulado tras leer los modos `L` a partir de las cargas de `s` y `t`. -/
def Gathers (A : Atlas) (L : List Mode) (s t : Tile) (B : ℤ) (c : After) : Prop :=
  ∃ V U K W G M P N : ℕ, c V U K W G M P N = true ∧
    Load ((Tile.collect Mode.left L).add s) V U K ∧
    Load ((Tile.collect Mode.right L).add t) W G M ∧
    (P:ℤ)-N = Mode.credit A L+B ∧ L.all (Mode.ok A) = true

theorem word_eq (u i n : ℕ) (h : n = 64*i) : word u n = Packet.field u i := by
  subst n
  rfl

theorem field_zero (u : ℕ) : Nat.mod u 18446744073709551616 = Packet.field u 0 := by
  rw [Packet.field,Nat.mul_zero,Nat.shiftRight_zero]
  rfl

/-- Un modo solo lee la zona de su tono. -/
theorem ok_congr {A A' : Atlas} {m : Mode} (h : A m.k = A' m.k) : m.ok A = m.ok A' := by
  rw [Mode.ok,Mode.ok,h]

theorem price_congr {A A' : Atlas} {m : Mode} (h : A m.k = A' m.k) : m.price A = m.price A' := by
  rw [Mode.price,Mode.price,h]

theorem loop_spec {A : Atlas} {Z : Zones} (hA : ∀ k ≤ 80, A k = atlas Z k) {c : After}
    (n u V U K W G M P N : ℕ) {s t : Tile} {B : ℤ}
    (hs : Load s V U K) (ht : Load t W G M) (hp : (P:ℤ)-N = B)
    (h : loop Z c n u V U K W G M P N = true) :
    Gathers A (Packet.modes n u) s t B c := by
  induction n generalizing u V U K W G M P N s t B with
  | zero =>
    refine ⟨V,U,K,W,G,M,P,N,h,?_,?_,?_,rfl⟩
    · have a := Load.zero.add hs
      rw [zero_add,zero_add,zero_add] at a
      exact a
    · have a := Load.zero.add ht
      rw [zero_add,zero_add,zero_add] at a
      exact a
    · rw [hp]
      simp [Packet.modes,Mode.credit]
  | succ n ih =>
    have h' : seek (Nat.mod u 18446744073709551616)
      (leaf Z (loop Z c n (Nat.shiftRight u 320)) u (Nat.mod u 18446744073709551616)
        V U K W G M P N) = true := h
    obtain ⟨k,x,y,tax,up,down,den,T,e⟩ := seek_spec h'
    rw [field_zero] at k T e
    rw [leaf,read,word_eq u 1 _ rfl,word_eq u 2 _ rfl,word_eq u 3 _ rfl,word_eq u 4 _ rfl] at e
    obtain ⟨p,q,a,o,r⟩ := mode_spec T rfl rfl rfl rfl rfl e
    have z : A (Packet.mode u).k = atlas Z (Packet.mode u).k := hA _ k
    rw [← ok_congr z] at o
    rw [← price_congr z] at r
    rw [post] at a
    have L := load_left (m := Packet.mode u) T (a := Packet.field u 1) (b := Packet.field u 2) rfl rfl
    have R := load_right (m := Packet.mode u) T (g := Packet.field u 3) rfl
    have f := ih (u := Nat.shiftRight u 320) (s := (Packet.mode u).left.add s)
      (t := (Packet.mode u).right.add t) (B := (Packet.mode u).price A+B)
      _ _ _ _ _ _ _ _ ?_ ?_ ?_ a
    · obtain ⟨V',U',K',W',G',M',P',N',i1,i2,i3,i4,i5⟩ := f
      refine ⟨V',U',K',W',G',M',P',N',i1,?_,?_,?_,?_⟩
      · rw [Tile.add_swap] at i2
        exact i2
      · rw [Tile.add_swap] at i3
        exact i3
      · rw [i4]
        simp only [Packet.modes,Mode.credit,List.map_cons,List.sum_cons]
        rw [shr_eq]
        ring
      · rw [Packet.modes,List.all_cons,o]
        exact i5
    · have j := L.add hs
      have e1 : Nat.add (Nat.add V (turn (Packet.field u 1) (gap (Packet.field u 1) 9223372036854775808) x))
          (turn (Packet.field u 2) (gap (Packet.field u 2) 9223372036854775808) y) =
        turn (Packet.field u 1) (gap (Packet.field u 1) 9223372036854775808) x+
          turn (Packet.field u 2) (gap (Packet.field u 2) 9223372036854775808) y+V := by
        simp only [Nat.add_eq]
        ring
      rw [e1,Nat.add_eq,Nat.add_eq,Nat.add_eq,Nat.mul_eq,Nat.add_comm U,Nat.add_comm K]
      exact j
    · have j := R.add ht
      rw [Nat.add_eq,Nat.add_eq,Nat.add_eq,Nat.mul_eq,Nat.add_comm W,Nat.add_comm G,Nat.add_comm M]
      exact j
    · rw [← r,← hp,Nat.add_eq,Nat.add_eq]
      push_cast
      ring

end Ruler170.Focus.Lite.Quick
