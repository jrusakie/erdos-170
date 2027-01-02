module

public import Ruler170.FocusQuickModes

/-! Lectura rápida de los sumandos de una fila: escalones y crédito. -/

@[expose] public section
namespace Ruler170.Focus.Lite.Quick

attribute [local irreducible] spread viewMask S

/-- Suma de los escalones en el cuarto `3-r`. -/
def height (r : ℕ) : Steps → ℕ
  | .nil => 0
  | .cons a k t => a*spread ((k+r)/4)+height r t

def mass : Steps → ℕ
  | .nil => 0
  | .cons a _ t => a+mass t

/-- Las listas `p` y `n` escriben el escalonado `w`. -/
def Ladder (w : Lite.Steps) (p n : Steps) : Prop :=
  ∀ i < 4, (w i).val = (height (3-i) p : ℤ)-height (3-i) n ∧ (w i).lim = (mass p : ℤ)+mass n

theorem Ladder.none : Ladder (Lite.Steps.fixed 0) .nil .nil := by
  intro i _
  constructor
  · change (0:ℤ)*(spread 1003:ℤ) = ((0:ℕ):ℤ)-((0:ℕ):ℤ)
    rw [Int.natCast_zero,zero_mul,sub_zero]
  · rfl

theorem prefix_read {k i : ℕ} (hk : k ≤ 4000) (hi : i < 4) (a : ℤ) :
    Lite.Steps.prefixCode k a i = ⟨a*(spread ((k+(3-i))/4):ℤ),|a|⟩ := by
  have e : min 1003 ((k+3-i)/4) = (k+(3-i))/4 := by omega
  rw [Lite.Steps.prefixCode,Word.scale,Word.below,e,Int.natCast_natAbs,mul_one]

theorem Word.add_eq (a b c d : ℤ) : Word.add ⟨a,b⟩ ⟨c,d⟩ = ⟨a+c,b+d⟩ := rfl

/-- Un escalón positivo. -/
theorem Ladder.up {w : Lite.Steps} {p n : Steps} (h : Ladder w p n) {k : ℕ} (hk : k ≤ 4000) (x : ℕ) :
    Ladder ((Lite.Steps.prefixCode k x).join w) (.cons x k p) n := by
  intro i hi
  obtain ⟨a,b⟩ := h i hi
  rw [Lite.Steps.join,prefix_read hk hi]
  constructor
  · simp only [Word.add,a,height]
    push_cast
    ring
  · simp only [Word.add,b,mass,Nat.abs_cast]
    push_cast
    ring

/-- Un escalón negativo. -/
theorem Ladder.down {w : Lite.Steps} {p n : Steps} (h : Ladder w p n) {k : ℕ} (hk : k ≤ 4000) (x : ℕ) :
    Ladder ((Lite.Steps.prefixCode k (-(x:ℤ))).join w) p (.cons x k n) := by
  intro i hi
  obtain ⟨a,b⟩ := h i hi
  rw [Lite.Steps.join,prefix_read hk hi]
  constructor
  · simp only [Word.add,a,height]
    push_cast
    ring
  · simp only [Word.add,b,mass,abs_neg,Nat.abs_cast]
    push_cast
    ring

theorem word_ext {u v : Word} (a : u.val = v.val) (b : u.lim = v.lim) : u = v := by
  cases u
  cases v
  simp_all

theorem join_assoc (a b c : Lite.Steps) : (a.join b).join c = a.join (b.join c) := by
  funext i
  apply word_ext <;> simp only [Lite.Steps.join,Word.add] <;> ring

theorem join_comm (a b : Lite.Steps) : a.join b = b.join a := by
  funext i
  apply word_ext <;> simp only [Lite.Steps.join,Word.add] <;> ring

theorem Ladder.of_eq {w w' : Lite.Steps} {p n : Steps} (h : Ladder w p n) (e : w' = w) :
    Ladder w' p n := e ▸ h

theorem fixed_join (a : Lite.Steps) : (Lite.Steps.fixed 0).join a = a := by
  funext i
  apply word_ext <;> simp [Lite.Steps.join,Lite.Steps.fixed,Word.add,Word.const]

theorem both_swap (a b c : Pair) : b.both (a.both c) = (a.both b).both c := by
  simp only [Pair.both,← join_assoc,join_comm a.left b.left,join_comm a.right b.right]

/-- Las cuatro listas escriben las dos partes de `s`. -/
def Scales (s : Pair) (p n q t : Steps) : Prop := Ladder s.left p n ∧ Ladder s.right q t

theorem Scales.zero_both {s : Pair} {p n q t : Steps} (h : Scales s p n q t) :
    Scales (Pair.zero.both s) p n q t := by
  simp only [Scales,Pair.zero,Pair.one,Pair.both,fixed_join]
  exact h

/-! ### Cada clase de sumando -/

theorem short_low {i : ℕ} (h : i ≤ 4000) : short (.low i) = true := Nat.ble_eq.mpr h
theorem short_tail {i : ℕ} (h : i ≤ 4000) : short (.tail i) = true := Nat.ble_eq.mpr h
theorem short_up {i j : ℕ} (h : i ≤ j) (h' : j ≤ 4000) : short (.up i j) = true :=
  (need_iff _ _).mpr ⟨Nat.ble_eq.mpr h,Nat.ble_eq.mpr h'⟩

theorem key_low (i : ℕ) : key (.low i) = i := rfl
theorem key_tail (i : ℕ) : key (.tail i) = 4096+i := rfl
theorem key_up (i j : ℕ) : key (.up i j) = 8192+i*4096+j := rfl

/-- Acepta el sumando `x`, entrega las listas ampliadas y el crédito nuevo. -/
def Adds (l : Ledger) (x : Item) (s : Pair) (B : ℤ) (c : Ends) : Prop :=
  ∃ p n q t P N, c p n q t P N = true ∧ Scales (x.code.both s) p n q t ∧
    (P:ℤ)-N = x.price l+B ∧ x.check l = true

variable {l : Ledger} {F : Books} {s : Pair} {B : ℤ} {c : Ends} {p n q t : Steps} {P N : ℕ}

theorem neg_natCast_neg (x : ℕ) : -(-(x:ℤ)) = (x:ℤ) := neg_neg _

theorem gate_spec {k x y d : ℕ} (hs : Scales s p n q t) (hB : (P:ℤ)-N = B)
    (h : gate c k x y d p n q t P N = true) : Adds l (.ends k x y d) s B c := by
  rw [gate,need_iff,need_iff,need_iff,Nat.ble_eq,Nat.ble_eq,Nat.ble_eq] at h
  obtain ⟨a,b,e,r⟩ := h
  refine ⟨_,_,_,_,_,_,r,⟨?_,?_⟩,?_,?_⟩
  · refine (((hs.1.down le_rfl y).down b x).up (Nat.sub_le _ _) y).of_eq ?_
    simp only [Item.code,Lite.gate,Lite.Steps.interval,Pair.one,Pair.both,neg_neg]
    funext i
    apply word_ext <;> simp only [Lite.Steps.join,Word.add] <;> ring
  · simp only [Item.code,Pair.one,Pair.both,fixed_join]
    exact hs.2
  · rw [Item.price,← hB,Nat.add_eq,Nat.mul_eq]
    push_cast
    rw [show (Lite.C:ℤ) = 100000000000000 by decide]
    ring
  · simp only [Nat.mul_eq] at e
    rw [Item.check,decide_eq_true_eq,sq]
    exact ⟨a,b,e⟩

theorem owes_spec {x : ℤ} {b : ℕ} (h : owes x b = true) : -(b:ℤ) ≤ x := by
  cases x with
  | ofNat a => exact le_trans (neg_nonpos.mpr (Int.natCast_nonneg b)) (Int.natCast_nonneg a)
  | negSucc a =>
    have e : a+1 ≤ b := by
      rw [owes,Nat.ble_eq] at h
      exact h
    rw [Int.negSucc_eq]
    omega

theorem wedge_spec {r : Bool} {k i j x y e b : ℕ} (hs : Scales s p n q t) (hB : (P:ℤ)-N = B)
    (hl : ∀ w, short w = true → l w = F (key w))
    (h : wedge F c r k i j x y e b p n q t P N = true) : Adds l (.cone r k i j x y e b) s B c := by
  rw [wedge,need_iff,need_iff,need_iff,need_iff,need_iff,need_iff,Nat.ble_eq,Nat.ble_eq,Nat.ble_eq,
    Nat.ble_eq,Nat.ble_eq,pick_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.succ_eq_add_one] at h2 h3 h4 h6 h7
  have h3 : e+(k+j) ≤ 4000 := h3
  have good : Item.check l (.cone r k i j x y e b) = true := by
    have g := hl (.tail e) (short_tail (by omega))
    have g' : F (4096+e) = l (.tail e) := g.symm
    rw [Item.check,decide_eq_true_eq]
    rw [show (Lite.C:ℕ) = 100000000000000 by decide]
    exact ⟨h1,h2,by omega,by omega,g' ▸ owes_spec h4,h5,h6⟩
  have cost : (P:ℤ)-N = Item.price l (.cone r k i j x y e b)+B := by
    rw [Item.price,hB,zero_add]
  cases r
  · rw [ite_eq_right (by decide)] at h7
    refine ⟨_,_,_,_,_,_,h7,⟨?_,?_⟩,cost,good⟩
    · refine (((hs.1.down (by omega) y).down (by omega) x).up (by omega) y).of_eq ?_
      simp only [Item.code,Lite.wedge,Bool.false_eq_true,ite_false,Lite.Steps.interval,Pair.one,
        Pair.both]
      funext i
      apply word_ext <;> simp only [Lite.Steps.join,Word.add] <;> ring
    · simp only [Item.code,Pair.one,Pair.both,fixed_join]
      exact hs.2
  · rw [ite_eq_left rfl] at h7
    refine ⟨_,_,_,_,_,_,h7,⟨?_,?_⟩,cost,good⟩
    · refine ((((hs.1.down (k := 4000-j) (by omega) y).down le_rfl x).up (k := 4000-i)
        (by omega) y).up (k := 4000-k) (by omega) x).of_eq ?_
      simp only [Item.code,Lite.wedge,ite_true,Lite.Steps.interval,Pair.one,Pair.both,neg_neg]
      funext i
      apply word_ext <;> simp only [Lite.Steps.join,Word.add] <;> ring
    · simp only [Item.code,Pair.one,Pair.both,fixed_join]
      exact hs.2

theorem bill_spec {c : ℕ → ℕ → Bool} {v : ℤ} {x : ℕ} (h : bill c v x P N = true) :
    ∃ P' N', c P' N' = true ∧ (P':ℤ)-N' = v*x+((P:ℤ)-N) := by
  cases v with
  | ofNat a =>
    refine ⟨_,_,h,?_⟩
    rw [Nat.add_eq,Nat.mul_eq,Int.ofNat_eq_natCast]
    push_cast
    ring
  | negSucc a =>
    refine ⟨_,_,h,?_⟩
    rw [Nat.add_eq,Nat.mul_eq,Int.negSucc_eq]
    push_cast
    ring

/-- El crédito se añade sobre listas que ya escriben el sumando. -/
theorem spend_add {w : Win} {v : ℤ} {x : ℕ} (e : v = l w) (k : w.valid = true) (hB : (P:ℤ)-N = B)
    (hs : Scales ((Item.use w x).code.both s) p n q t) (h : bill (c p n q t) v x P N = true) :
    Adds l (.use w x) s B c := by
  obtain ⟨P',N',i,j⟩ := bill_spec h
  exact ⟨_,_,_,_,_,_,i,hs,by rw [j,hB,e,Item.price],k⟩

theorem spend_low {w x : ℕ} (hs : Scales s p n q t) (hB : (P:ℤ)-N = B)
    (hl : ∀ w, short w = true → l w = F (key w)) (b : w ≤ 4000)
    (h : bill (c p (.cons x w n) q t) (F w) x P N = true) : Adds l (.use (.low w) x) s B c := by
  refine spend_add ((hl _ (short_low b)).trans (by rw [key_low])).symm rfl hB ⟨hs.1.down b x,?_⟩ h
  simp only [Item.code,Win.code,Pair.one,Pair.both,fixed_join]
  exact hs.2

theorem spend_tail {i x : ℕ} (hs : Scales s p n q t) (hB : (P:ℤ)-N = B)
    (hl : ∀ w, short w = true → l w = F (key w)) (b : i ≤ 4000)
    (h : bill (c p n (.cons x 4000 q) (.cons x i t)) (F (4096+i)) x P N = true) :
    Adds l (.use (.tail i) x) s B c := by
  refine spend_add ((hl _ (short_tail b)).trans (by rw [key_tail])).symm (decide_eq_true b) hB
    ⟨?_,?_⟩ h
  · simp only [Item.code,Win.code,Pair.two,Pair.both,fixed_join]
    exact hs.1
  · refine ((hs.2.down b x).up (k := 4000) le_rfl x).of_eq ?_
    simp only [Item.code,Win.code,Lite.Steps.interval,Pair.two,Pair.both,neg_neg]
    funext i
    apply word_ext <;> simp only [Lite.Steps.join,Word.add] <;> ring

theorem spend_up {i j x : ℕ} (hs : Scales s p n q t) (hB : (P:ℤ)-N = B)
    (hl : ∀ w, short w = true → l w = F (key w)) (b : i ≤ j) (b' : j ≤ 4000)
    (h : bill (c (.cons x j p) (.cons x i n) q t) (F (8192+i*4096+j)) x P N = true) :
    Adds l (.use (.up i j) x) s B c := by
  refine spend_add ((hl _ (short_up b b')).trans (by rw [key_up])).symm (decide_eq_true b) hB
    ⟨?_,?_⟩ h
  · refine ((hs.1.down (b.trans b') x).up b' x).of_eq ?_
    simp only [Item.code,Win.code,Lite.Steps.interval,Pair.one,Pair.both,neg_neg]
    funext i
    apply word_ext <;> simp only [Lite.Steps.join,Word.add] <;> ring
  · simp only [Item.code,Win.code,Pair.one,Pair.both,fixed_join]
    exact hs.2

theorem win_low {w : ℕ} (a : w ≤ 4095) : Packet.win w = .low w := by
  rw [Packet.win,ite_eq_left (Nat.lt_succ_of_le a)]

theorem win_tail {w : ℕ} (a : ¬ w ≤ 4095) (b : w ≤ 8191) : Packet.win w = .tail (w-4096) := by
  rw [Packet.win,ite_eq_right (fun z ↦ a (Nat.le_of_lt_succ z)),ite_eq_left (Nat.lt_succ_of_le b)]

theorem win_up {w : ℕ} (a : ¬ w ≤ 4095) (b : ¬ w ≤ 8191) :
    Packet.win w = .up ((w-8192) >>> 12) (w%4096) := by
  rw [Packet.win,ite_eq_right (fun z ↦ a (Nat.le_of_lt_succ z)),
    ite_eq_right (fun z ↦ b (Nat.le_of_lt_succ z))]

theorem code_tail {w : ℕ} (a : ¬ w ≤ 4095) : 4096+(w-4096) = w := by omega

theorem code_up {w : ℕ} (b : ¬ w ≤ 8191) : 8192+(w-8192) >>> 12*4096+w%4096 = w := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- Las tres ramas de `spend`, con las comparaciones ya leídas. -/
theorem spend_cases {w x : ℕ} (h : spend F c w x p n q t P N = true) :
    (w ≤ 4095 ∧ w ≤ 4000 ∧ bill (c p (.cons x w n) q t) (F w) x P N = true) ∨
    (¬ w ≤ 4095 ∧ w ≤ 8191 ∧ w-4096 ≤ 4000 ∧
      bill (c p n (.cons x 4000 q) (.cons x (w-4096) t)) (F w) x P N = true) ∨
    (¬ w ≤ 4095 ∧ ¬ w ≤ 8191 ∧ (w-8192) >>> 12 ≤ w%4096 ∧ w%4096 ≤ 4000 ∧
      bill (c (.cons x (w%4096) p) (.cons x ((w-8192) >>> 12) n) q t) (F w) x P N = true) := by
  rw [spend,pick_iff,need_iff,pick_iff,need_iff,need_iff,need_iff] at h
  rcases h with ⟨a,b,r⟩|⟨a,⟨b,d,r⟩|⟨b,d,d',r⟩⟩
  · exact Or.inl ⟨Nat.ble_eq.mp a,Nat.ble_eq.mp b,r⟩
  · exact Or.inr (Or.inl ⟨ble_false a,Nat.ble_eq.mp b,Nat.ble_eq.mp d,r⟩)
  · exact Or.inr (Or.inr ⟨ble_false a,ble_false b,Nat.ble_eq.mp d,Nat.ble_eq.mp d',r⟩)

theorem spend_spec {w x : ℕ} (hs : Scales s p n q t) (hB : (P:ℤ)-N = B)
    (hl : ∀ w, short w = true → l w = F (key w))
    (h : spend F c w x p n q t P N = true) : Adds l (.use (Packet.win w) x) s B c := by
  rcases spend_cases h with ⟨a,b,r⟩|⟨a,b,d,r⟩|⟨a,b,d,d',r⟩
  · rw [win_low a]
    exact spend_low hs hB hl b r
  · rw [win_tail a b]
    rw [← congrArg F (code_tail a)] at r
    exact spend_tail hs hB hl d r
  · rw [win_up a b]
    rw [← congrArg F (code_up b)] at r
    exact spend_up hs hB hl d d' r

/-- Lo leído de los sumandos `L` a partir de `s` y del crédito `B`. -/
def Collects (l : Ledger) (L : List Item) (s : Pair) (B : ℤ) (c : Ends) : Prop :=
  ∃ p n q t P N, c p n q t P N = true ∧ Scales ((Pair.collect Item.code L).both s) p n q t ∧
    (P:ℤ)-N = Item.credit l L+B ∧ L.all (Item.check l) = true

theorem items_spec (hl : ∀ w, short w = true → l w = F (key w)) (m u : ℕ)
    (hs : Scales s p n q t) (hB : (P:ℤ)-N = B) (h : items F c m u p n q t P N = true) :
    Collects l (Packet.items m u) s B c := by
  induction m generalizing u p n q t P N s B with
  | zero => exact ⟨_,_,_,_,_,_,h,hs.zero_both,by rw [hB]; simp [Packet.items,Item.credit],rfl⟩
  | succ m ih =>
    have tail (x : Item) (u' : ℕ) (e : Packet.items (m+1) u = x :: Packet.items m u')
        (a : Adds l x s B (items F c m u')) : Collects l (Packet.items (m+1) u) s B c := by
      obtain ⟨p',n',q',t',P',N',a1,a2,a3,a4⟩ := a
      obtain ⟨p2,n2,q2,t2,P2,N2,b1,b2,b3,b4⟩ := ih u' a2 a3 a1
      refine ⟨p2,n2,q2,t2,P2,N2,b1,?_,?_,?_⟩
      · rw [e]
        rw [both_swap] at b2
        exact b2
      · rw [b3,e]
        simp only [Item.credit,List.map_cons,List.sum_cons]
        ring
      · rw [e,List.all_cons,a4]
        exact b4
    have h' : (@Bool.rec (fun _ ↦ Bool)
        (@Bool.rec (fun _ ↦ Bool)
          (spend F (items F c m (u >>> 128)) (Packet.field u 0-8192) (Packet.field u 1) p n q t P N)
          (wedge F (items F c m (u >>> 512)) (Nat.beq (Packet.field u 0) 4097) (Packet.field u 1)
            (Packet.field u 2) (Packet.field u 3) (Packet.field u 4) (Packet.field u 5)
            (Packet.field u 6) (Packet.field u 7) p n q t P N) (Nat.ble (Packet.field u 0) 8191))
        (gate (items F c m (u >>> 256)) (Packet.field u 0) (Packet.field u 1) (Packet.field u 2)
          (Packet.field u 3) p n q t P N) (Nat.ble (Packet.field u 0) 4095)) = true := by
      rw [← field_zero]
      exact h
    rw [pick_iff,pick_iff] at h'
    rcases h' with ⟨a,h'⟩|⟨a,⟨b,h'⟩|⟨b,h'⟩⟩
    · have a : Packet.field u 0 ≤ 4095 := Nat.ble_eq.mp a
      exact tail _ _ (by rw [Packet.items]; exact ite_eq_left (by omega)) (gate_spec hs hB h')
    · have a : ¬ Packet.field u 0 ≤ 4095 := ble_false a
      have b : Packet.field u 0 ≤ 8191 := Nat.ble_eq.mp b
      refine tail _ _ ?_ (wedge_spec hs hB hl h')
      rw [Packet.items]
      exact (ite_eq_right (by omega)).trans (ite_eq_left (by omega))
    · have a : ¬ Packet.field u 0 ≤ 4095 := ble_false a
      have b : ¬ Packet.field u 0 ≤ 8191 := ble_false b
      refine tail _ _ ?_ (spend_spec hs hB hl h')
      rw [Packet.items]
      exact (ite_eq_right (by omega)).trans (ite_eq_right (by omega))

end Ruler170.Focus.Lite.Quick
