module

public import Ruler170.FocusQuickItems

/-! Las dieciséis comprobaciones de una desigualdad, con la muestra leída una sola vez. -/

@[expose] public section
namespace Ruler170.Focus.Lite.Quick

theorem spread_step (m : ℕ) : spread (m+1) = 1+radix*spread m := by
  have h : 2 ≤ radix := by decide
  rw [spread,spread,← Nat.geomSum_eq h,← Nat.geomSum_eq h,Finset.sum_range_succ',Finset.mul_sum,
    pow_zero,Nat.add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ pow_succ' radix i

theorem one_eq : 1000000000000000000 = S := by decide
theorem two_eq : 2000000000000000000 = 2*S := by decide
theorem top_eq : 384000000000000000000 = 384*S := by decide

attribute [local irreducible] spread viewMask S

/-! ### Una lectura aceptada -/

theorem cells_of {W : Word} {p n : ℕ}
    (v : W.val+W.lim*((spread 1003:ℤ)-spread 1000) = (p:ℤ)-n) (pos : 0 ≤ W.lim)
    (m : 3*W.lim < 2^159) (h : seen p n = true) : Focus.cells W = true := by
  rw [seen,need_iff,Nat.ble_eq] at h
  obtain ⟨l,r⟩ := h
  have r : (p-n) &&& viewMask = p-n := Nat.eq_of_beq_eq_true r
  have a : |W.lim| = W.lim := abs_of_nonneg pos
  have e : W.val+(W.lim*(spread 1003:ℤ)-W.lim*(spread 1000:ℤ)) = ((p-n : ℕ):ℤ) := by
    rw [Int.natCast_sub l,← v]
    ring
  rw [Focus.cells,Word.inside,Word.accept]
  simp only [Word.add,Word.sub,Word.const,Word.scale,Word.below,Int.natCast_natAbs,a,
    show min 1003 1000 = 1000 by decide,e,Int.toNat_natCast,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨by linarith only [m],Int.natCast_nonneg _⟩,r⟩

/-! ### Las cuatro lecturas sucesivas -/

/-- Siguiente nodo de un valor entero. -/
def after (x : ℤ) : ℤ := (x+2^159)/(radix:ℤ)

theorem shift_read {w m : ℕ} {x : ℤ} (h : (w:ℤ) = x+2^159*(spread (m+1):ℤ)) :
    ((w >>> 160 : ℕ):ℤ) = after x+2^159*(spread m:ℤ) := by
  have e : ((2^160 : ℕ):ℤ) = (radix:ℤ) := rfl
  have z : (radix:ℤ) ≠ 0 := by decide
  have s : (spread (m+1):ℤ) = 1+(radix:ℤ)*(spread m:ℤ) := by
    rw [spread_step,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  rw [Nat.shiftRight_eq_div_pow,Int.natCast_ediv,h,s,e,after]
  generalize (2:ℤ)^159 = H
  rw [show x+H*(1+(radix:ℤ)*(spread m:ℤ)) = x+H+(radix:ℤ)*(H*(spread m:ℤ)) by ring,
    Int.add_mul_ediv_left _ _ z]

/-- Los nodos de `curve` con sus cuatro lecturas explícitas. -/
def shape (X Y Z T M : ℤ) : Quad :=
  ⟨.scale 6 ⟨Y,M⟩,
   ((Word.scale 12 ⟨Y,M⟩).add (.scale 6 ⟨Z,M⟩)).sub
    ((Word.scale 2 ((Word.add ⟨X,M⟩ ⟨Z,M⟩).sub (.scale 2 ⟨Y,M⟩))).add
      ((Word.add ⟨Y,M⟩ ⟨T,M⟩).sub (.scale 2 ⟨Z,M⟩))),
   ((Word.scale 6 ⟨Y,M⟩).add (.scale 12 ⟨Z,M⟩)).sub
    (((Word.add ⟨X,M⟩ ⟨Z,M⟩).sub (.scale 2 ⟨Y,M⟩)).add
      (.scale 2 ((Word.add ⟨Y,M⟩ ⟨T,M⟩).sub (.scale 2 ⟨Z,M⟩)))),
   .scale 6 ⟨Z,M⟩⟩

theorem curve_eq (X M : ℤ) :
    curve ⟨X,M⟩ = shape X (after X) (after (after X)) (after (after (after X))) M := rfl

/-- Una esquina: combinación de las cuatro lecturas, del escalonado y de sus cotas. -/
def point (X Y Z T M y m : ℤ) (a b c d e f : ℕ) : Word :=
  ⟨-(a:ℤ)*X+b*Y+c*Z-d*T+f*y,e*M+f*m⟩

theorem quarter0 (X Y Z T M y m : ℤ) : ((shape X Y Z T M).quarter 0).offset ⟨y,m⟩ =
    ⟨point X Y Z T M y m 0 384 0 0 384 1,point X Y Z T M y m 32 1104 96 16 1344 3,
      point X Y Z T M y m 52 1032 204 32 1488 3,point X Y Z T M y m 21 315 105 15 528 1⟩ := by
  simp only [Quad.quarter,Quad.offset,Quad.half,shape,Word.scale,Word.add,Word.sub,point]
  norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> ring

theorem quarter1 (X Y Z T M y m : ℤ) : ((shape X Y Z T M).quarter 1).offset ⟨y,m⟩ =
    ⟨point X Y Z T M y m 21 315 105 15 528 1,point X Y Z T M y m 74 858 426 58 1680 3,
      point X Y Z T M y m 76 756 540 68 1728 3,point X Y Z T M y m 24 216 216 24 576 1⟩ := by
  simp only [Quad.quarter,Quad.offset,Quad.half,Quad.right,Quad.flip,shape,Word.scale,Word.add,
    Word.sub,point]
  norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> ring

theorem quarter2 (X Y Z T M y m : ℤ) : ((shape X Y Z T M).quarter 2).offset ⟨y,m⟩ =
    ⟨point X Y Z T M y m 24 216 216 24 576 1,point X Y Z T M y m 68 540 756 76 1728 3,
      point X Y Z T M y m 58 426 858 74 1680 3,point X Y Z T M y m 15 105 315 21 528 1⟩ := by
  simp only [Quad.quarter,Quad.offset,Quad.half,Quad.right,Quad.flip,shape,Word.scale,Word.add,
    Word.sub,point]
  norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> ring

theorem quarter3 (X Y Z T M y m : ℤ) : ((shape X Y Z T M).quarter 3).offset ⟨y,m⟩ =
    ⟨point X Y Z T M y m 15 105 315 21 528 1,point X Y Z T M y m 32 204 1032 52 1488 3,
      point X Y Z T M y m 16 96 1104 32 1344 3,point X Y Z T M y m 0 0 384 0 384 1⟩ := by
  simp only [Quad.quarter,Quad.offset,Quad.half,Quad.right,Quad.flip,shape,Word.scale,Word.add,
    Word.sub,point]
  norm_num
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> ring

theorem tip_eq : (tip:ℤ) = (spread 1003:ℤ)-(spread 1000:ℤ) := by
  have r (m : ℕ) : spread m ≤ spread (m+1) := by
    rw [spread_step]
    exact (Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_add_left _ _)
  exact Int.natCast_sub ((r 1000).trans ((r 1001).trans (r 1002)))

theorem half_eq : (half159:ℤ) = 2^159 := by decide

theorem corner_spec {w x y z M m s t a b c d e f : ℕ} {X Y Z T v : ℤ}
    (hw : (w:ℤ) = X+2^159*(spread 1003:ℤ)) (hx : (x:ℤ) = Y+2^159*(spread 1002:ℤ))
    (hy : (y:ℤ) = Z+2^159*(spread 1001:ℤ)) (hz : (z:ℤ) = T+2^159*(spread 1000:ℤ))
    (hv : (s:ℤ)-t = v) (bound : 3*(e*M+f*m) < 2^159)
    (h : corner w x y z M m s t a b c d e f = true) :
    Focus.cells (point X Y Z T M v m a b c d e f) = true := by
  have b' : 3*((e:ℤ)*M+f*m) < 2^159 := by exact_mod_cast bound
  refine cells_of ?_ (by rw [point]; positivity) b' h
  simp only [point,Nat.add_eq,Nat.mul_eq,rise,fall,J]
  push_cast
  rw [tip_eq,half_eq,hw,hx,hy,hz,← hv]
  ring

/-- Desplazamiento de un cuarto del escalonado, con el valor constante `l`. -/
theorem stair_eq (r : ℕ) (s : Steps) : stair r s = height r s := by
  have g : ∀ s : Steps, @Steps.rec (fun _ ↦ ℕ) 0 (fun a k _ t ↦
      Nat.add (Nat.shiftLeft a (Nat.mul 160 (Nat.div (Nat.add k r) 4))) t) s =
      (radix-1)*height r s+mass s := by
    intro s
    induction s with
    | nil => rfl
    | cons a k t ih =>
      have e : a <<< (160*((k+r)/4)) = a*((radix-1)*spread ((k+r)/4)+1) := by
        have q : (radix-1)*spread ((k+r)/4)+1 = radix^((k+r)/4) := by
          have u := Nat.geomSum_eq (show 2 ≤ radix by decide) ((k+r)/4)
          have v := Nat.sub_add_cancel (Nat.one_le_pow ((k+r)/4) radix (by decide))
          have d : (radix-1) ∣ radix^((k+r)/4)-1 := by
            simpa using Nat.sub_dvd_pow_sub_pow radix 1 ((k+r)/4)
          rw [spread,Nat.mul_div_cancel' d,v]
        rw [q,Nat.shiftLeft_eq,radix,← pow_mul]
      calc _ = a <<< (160*((k+r)/4))+@Steps.rec (fun _ ↦ ℕ) 0 (fun a k _ t ↦
            Nat.add (Nat.shiftLeft a (Nat.mul 160 (Nat.div (Nat.add k r) 4))) t) t := rfl
        _ = _ := by
          rw [ih,e,height,mass]
          ring
  have m : ∀ s : Steps, total s = mass s := by
    intro s
    induction s with
    | nil => rfl
    | cons a k t ih => exact congrArg (a+·) ih
  have h : stair r s = (((radix-1)*height r s+mass s)-mass s)/(radix-1) := by
    rw [stair,g,m]
    rfl
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem total_eq (s : Steps) : total s = mass s := by
  induction s with
  | nil => rfl
  | cons a k t ih => exact congrArg (a+·) ih

/-! ### Cotas y desplazamientos -/

theorem bulk_eq (U K : ℕ) : bulk U K = 2*S*U+K :=
  congrArg (fun x ↦ Nat.add (Nat.mul x U) K) two_eq

theorem heft_eq (p n : Steps) (l l' : ℕ) : heft p n l l' = 384*S*(mass p+mass n+(l+l')) := by
  rw [heft,total_eq,total_eq]
  exact congrArg (fun x ↦ Nat.mul x (mass p+mass n+(l+l')))
    top_eq

theorem lift_eq (r : ℕ) (s : Steps) (l : ℕ) :
    lift r s l = 384*S*(height r s+l*spread 1003) := by
  rw [lift,stair_eq]
  exact congrArg (fun x ↦ Nat.mul x (height r s+l*spread 1003))
    top_eq

theorem calm_spec {M m : ℕ} (h : calm M m = true) : 3*(1728*M+3*m) < half159 :=
  Nat.lt_of_succ_le (Nat.ble_eq.mp h)

theorem raise_eq {V U K : ℕ} (h : S*U+K ≤ half159) :
    (raise V U K:ℤ) = (V:ℤ)-(S:ℤ)*(spread 1003:ℤ)*U-K*(spread 1003:ℤ)+2^159*(spread 1003:ℤ) := by
  have e : raise V U K = V+spread 1003*(half159-(S*U+K)) :=
    congrArg (fun x ↦ Nat.add V (Nat.mul J (Nat.sub half159 (Nat.add (Nat.mul x U) K))))
      one_eq
  rw [e,Int.natCast_add,Int.natCast_mul,Int.natCast_sub h,half_eq]
  push_cast
  ring

theorem shift_twice (w a b : ℕ) : w >>> (a+b) = (w >>> a) >>> b := Nat.shiftRight_add w a b

/-! ### La desigualdad completa -/

theorem four_iff (a b c d : Bool) :
    four a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by
  rw [four,need_iff,need_iff,need_iff]

theorem flat_of {a b c d : Word} (ha : Focus.cells a = true) (hb : Focus.cells b = true)
    (hc : Focus.cells c = true) (hd : Focus.cells d = true) : Quad.flat ⟨a,b,c,d⟩ = true := by
  rw [Quad.flat,ha,hb,hc,hd]
  rfl

/-- Lo que una esquina aceptada dice de la combinación correspondiente. -/
def Reads (c : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Word) (M m : ℕ) : Prop :=
  ∀ a b c' d e f, 3*(e*M+f*m) < 2^159 → c a b c' d e f = true → Focus.cells (g a b c' d e f) = true

theorem room {M m e f : ℕ} (b : 3*(1728*M+3*m) < 2^159) (he : e ≤ 1728) (hf : f ≤ 3) :
    3*(e*M+f*m) < 2^159 :=
  (Nat.mul_le_mul_left 3 (Nat.add_le_add (Nat.mul_le_mul_right M he)
    (Nat.mul_le_mul_right m hf))).trans_lt b

theorem face0_spec {c g M m} (r : Reads c g M m) (b : 3*(1728*M+3*m) < 2^159) (h : face0 c = true) :
    Quad.flat ⟨g 0 384 0 0 384 1,g 32 1104 96 16 1344 3,g 52 1032 204 32 1488 3,
      g 21 315 105 15 528 1⟩ = true := by
  have h := (four_iff _ _ _ _).mp h
  exact flat_of (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.2)

theorem face1_spec {c g M m} (r : Reads c g M m) (b : 3*(1728*M+3*m) < 2^159) (h : face1 c = true) :
    Quad.flat ⟨g 21 315 105 15 528 1,g 74 858 426 58 1680 3,g 76 756 540 68 1728 3,
      g 24 216 216 24 576 1⟩ = true := by
  have h := (four_iff _ _ _ _).mp h
  exact flat_of (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.2)

theorem face2_spec {c g M m} (r : Reads c g M m) (b : 3*(1728*M+3*m) < 2^159) (h : face2 c = true) :
    Quad.flat ⟨g 24 216 216 24 576 1,g 68 540 756 76 1728 3,g 58 426 858 74 1680 3,
      g 15 105 315 21 528 1⟩ = true := by
  have h := (four_iff _ _ _ _).mp h
  exact flat_of (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.2)

theorem face3_spec {c g M m} (r : Reads c g M m) (b : 3*(1728*M+3*m) < 2^159) (h : face3 c = true) :
    Quad.flat ⟨g 15 105 315 21 528 1,g 32 204 1032 52 1488 3,g 16 96 1104 32 1344 3,
      g 0 0 384 0 384 1⟩ = true := by
  have h := (four_iff _ _ _ _).mp h
  exact flat_of (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.1)
    (r _ _ _ _ _ _ (room b (by decide) (by decide)) h.2.2.2)

/-- Las cuatro lecturas desplazadas de una misma muestra. -/
theorem reads {w M m : ℕ} {X : ℤ} (hw : (w:ℤ) = X+2^159*(spread 1003:ℤ)) (s t : ℕ) :
    Reads (corner w (Nat.shiftRight w 160) (Nat.shiftRight w 320) (Nat.shiftRight w 480) M m s t)
      (point X (after X) (after (after X)) (after (after (after X))) M ((s:ℤ)-t) m) M m := by
  have w1 : ((Nat.shiftRight w 160:ℕ):ℤ) = after X+2^159*(spread 1002:ℤ) := shift_read hw
  have w2 : ((Nat.shiftRight w 320:ℕ):ℤ) = after (after X)+2^159*(spread 1001:ℤ) := by
    rw [show Nat.shiftRight w 320 = Nat.shiftRight (Nat.shiftRight w 160) 160 from shift_twice w 160 160]
    exact shift_read w1
  have w3 : ((Nat.shiftRight w 480:ℕ):ℤ) = after (after (after X))+2^159*(spread 1000:ℤ) := by
    rw [show Nat.shiftRight w 480 = Nat.shiftRight (Nat.shiftRight w 320) 160 from shift_twice w 320 160]
    exact shift_read w2
  intro a b c d e f r k
  exact corner_spec hw w1 w2 w3 rfl r k

theorem good_of {M : ℕ} {X : ℤ} (h : M < 2^159) : Word.good ⟨X,M⟩ = true := by
  rw [Word.good]
  refine decide_eq_true ?_
  change (M:ℤ) < 2^159
  exact_mod_cast h

theorem inspect_of {X M : ℤ} {z : ℕ → Word} (g : Word.good ⟨X,M⟩ = true)
    (h0 : checkAt 0 (curve ⟨X,M⟩) 0 (z 0) = true) (h1 : checkAt 0 (curve ⟨X,M⟩) 1 (z 1) = true)
    (h2 : checkAt 0 (curve ⟨X,M⟩) 2 (z 2) = true) (h3 : checkAt 0 (curve ⟨X,M⟩) 3 (z 3) = true) :
    inspect 0 ⟨X,M⟩ z = true := by
  have e : inspect 0 ⟨X,M⟩ z = (Word.good ⟨X,M⟩ && checkAt 0 (curve ⟨X,M⟩) 0 (z 0) &&
    checkAt 0 (curve ⟨X,M⟩) 1 (z 1) && checkAt 0 (curve ⟨X,M⟩) 2 (z 2) &&
    checkAt 0 (curve ⟨X,M⟩) 3 (z 3)) := rfl
  rw [e,g,h0,h1,h2,h3]
  rfl

theorem check_of {X M y m : ℤ} {r : ℕ} {z : Word} (e : Word.scale 384 z = ⟨y,m⟩)
    (h : Quad.flat (((shape X (after X) (after (after X)) (after (after (after X))) M).quarter r).offset
      ⟨y,m⟩) = true) : checkAt 0 (curve ⟨X,M⟩) r z = true := by
  rw [checkAt,e,curve_eq,Quad.check]
  exact h

/-- Las cuatro caras aceptadas son las cuatro comprobaciones de `inspect`. -/
theorem faces_spec {w M m : ℕ} {X : ℤ} {p n : Steps} {l l' : ℕ} {z : ℕ → Word}
    (hw : (w:ℤ) = X+2^159*(spread 1003:ℤ)) (b : 3*(1728*M+3*m) < 2^159)
    (hz : ∀ i < 4, Word.scale 384 (z i) = ⟨(lift (3-i) p l':ℤ)-lift (3-i) n l,m⟩)
    (h : faces w (Nat.shiftRight w 160) (Nat.shiftRight w 320) (Nat.shiftRight w 480) M m p n l l' = true) :
    inspect 0 ⟨X,M⟩ z = true := by
  have h := (four_iff _ _ _ _).mp h
  have g : M < 2^159 := by omega
  refine inspect_of (good_of g) (check_of (hz 0 (by decide)) ?_)
    (check_of (hz 1 (by decide)) ?_) (check_of (hz 2 (by decide)) ?_) (check_of (hz 3 (by decide)) ?_)
  · rw [quarter0]
    exact face0_spec (reads hw _ _) b h.1
  · rw [quarter1]
    exact face1_spec (reads hw _ _) b h.2.1
  · rw [quarter2]
    exact face2_spec (reads hw _ _) b h.2.2.1
  · rw [quarter3]
    exact face3_spec (reads hw _ _) b h.2.2.2

theorem parts (l : ℤ) : ((Int.toNat l:ℕ):ℤ)-((Int.toNat (Int.neg l):ℕ):ℤ) = l ∧
    ((Int.toNat l:ℕ):ℤ)+((Int.toNat (Int.neg l):ℕ):ℤ) = |l| := by
  change ((Int.toNat l:ℕ):ℤ)-((Int.toNat (-l):ℕ):ℤ) = l ∧
    ((Int.toNat l:ℕ):ℤ)+((Int.toNat (-l):ℕ):ℤ) = |l|
  rcases abs_cases l with h | h <;> omega

theorem scaled {w : Lite.Steps} {p n : Steps} (hw : Ladder w p n) (l : ℤ) (i : ℕ) (hi : i < 4) :
    Word.scale 384 (w.charged l i) =
      ⟨(lift (3-i) p (Int.toNat (Int.neg l)):ℤ)-lift (3-i) n (Int.toNat l),
        (heft p n (Int.toNat l) (Int.toNat (Int.neg l)):ℕ)⟩ := by
  obtain ⟨a,b⟩ := hw i hi
  obtain ⟨c,d⟩ := parts l
  rw [lift_eq,lift_eq,heft_eq]
  apply word_ext
  · simp only [Lite.Steps.charged,Word.scale,Word.sub,Word.const,a]
    push_cast
    generalize (Int.toNat l:ℤ) = x at c ⊢
    generalize (Int.toNat (Int.neg l):ℤ) = y at c ⊢
    rw [← c]
    ring
  · simp only [Lite.Steps.charged,Word.scale,Word.sub,Word.const,b,Int.natCast_natAbs,← d]
    push_cast
    rw [abs_of_nonneg (show (0:ℤ) ≤ (S:ℤ) from Int.natCast_nonneg _),
      abs_of_nonneg (show (0:ℤ) ≤ 384 by decide)]
    ring

theorem side_spec {t : Tile} {V U K : ℕ} {p n : Steps} {w : Lite.Steps} {l : ℤ}
    (ht : Load t V U K) (hw : Ladder w p n)
    (h : side V U K p n (Int.toNat l) (Int.toNat (Int.neg l)) = true) :
    t.paid 0 (w.charged l) = true := by
  rw [side,need_iff] at h
  obtain ⟨b,h⟩ := h
  have b := calm_spec b
  have e : half159 = 2^159 := by exact_mod_cast half_eq
  rw [e] at b
  have m0 : S*U+K ≤ half159 := by
    have u := bulk_eq U K
    rw [Nat.mul_assoc] at u
    rw [e]
    omega
  have r := raise_eq (V := V) m0
  have s : t.samples.sub (.const t.cost) =
      ⟨(V:ℤ)-(S:ℤ)*(spread 1003:ℤ)*U-K*(spread 1003:ℤ),(bulk U K:ℕ)⟩ := by
    rw [bulk_eq]
    apply word_ext
    · simp only [Word.sub,Word.const,ht.val,ht.cost]
    · simp only [Word.sub,Word.const,ht.lim,ht.cost,Int.natAbs_natCast]
      push_cast
      ring
  rw [Tile.paid,s]
  exact faces_spec r b (scaled hw l) h

end Ruler170.Focus.Lite.Quick
