module

public import Gruppen2048.FifthOrbit
public import Gruppen2048.FifthPairs
public import Gruppen2048.FifthLayer
public import Gruppen2048.FifthAdm

/-! Volle Automorphismengruppe einer Pc-Gruppe als Kette mit Primindizes, mit geprüfter Vollständigkeit. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.Full

open PC State Descent LastPair ThirdSingle Chain
open scoped commutatorElement

variable {Q : Type} [Group Q] {rs : Code} {xs : List Q}

/-! ### Prim aus einseitigen Prüfungen -/

theorem prim_cons {Γ : Type} [Group Γ] {g : Γ} {p : ℕ} {l : List (Γ × ℕ)} (h : Prim l) (hp : p.Prime) (h1 : g^p ∈ cl (l.map Prod.fst))
    (h2 : ∀ k ∈ l.map Prod.fst, g*k*g⁻¹ ∈ cl (l.map Prod.fst)) : Prim ((g,p)::l) := by
  set K := cl (l.map Prod.fst) with hK
  have a (k : Γ) (hk : k ∈ K) : g*k*g⁻¹ ∈ K := by
    have : K ≤ K.comap (MulAut.conj g).toMonoidHom := (Subgroup.closure_le _).mpr fun k hk => h2 k hk
    exact this hk
  have b (j : ℕ) (k : Γ) (hk : k ∈ K) : g^j*k*(g^j)⁻¹ ∈ K := by
    induction j with
    | zero => simpa using hk
    | succ j ih =>
      have := a _ ih
      rwa [show g*(g^j*k*(g^j)⁻¹)*g⁻¹ = g^(j+1)*k*(g^(j+1))⁻¹ by rw [pow_succ']; group] at this
  refine ⟨h,hp,h1,fun k hk => ⟨a k hk,?_⟩⟩
  have h3 := b (p-1) _ (K.mul_mem (K.mul_mem (K.inv_mem h1) hk) h1)
  have e : g^p = g^(p-1)*g := by rw [← pow_succ,Nat.sub_add_cancel hp.one_le]
  have : g^(p-1)*((g^p)⁻¹*k*g^p)*(g^(p-1))⁻¹ = g⁻¹*k*g := by
    have h4 : g^(p-1) = g^p*g⁻¹ := by rw [e,mul_inv_cancel_right]
    rw [h4]; 
    have h6 : Commute (g^p) g⁻¹ := ((Commute.refl g).pow_left p).inv_right
    rw [h6.eq]; group
  rwa [this] at h3

/-! ### Produkttafel -/

/-- Auswertung wie `PC.eval`, mit schnellen Zahlenschritten. -/
def ev (m : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | x::l,n => bif Nat.beq (n%2) 1 then m (ev m l (n/2)) x else ev m l (n/2)

/-- Eine Rechenvorschrift für Codes, die in der Gruppe das Produkt trifft. -/
structure Rule (rs : Code) (xs : List Q) (m : ℕ → ℕ → ℕ) : Prop where
  lt : ∀ a b, m a b < 2^rs.length
  word : ∀ a b, PC.word xs (m a b) = PC.word xs a * PC.word xs b

theorem Rule.ev {m : ℕ → ℕ → ℕ} (h : Rule rs xs m) : ∀ (e : List ℕ) (n : ℕ), PC.word xs (ev m e n) = PC.word (e.map (PC.word xs)) n
  | [],n => by rw [Full.ev,PC.word_zero]; rfl
  | x::l,n => by
    rw [Full.ev,List.map_cons,PC.word,Nat.testBit_zero,← Rule.ev h l,Nat.shiftRight_one]
    by_cases h1 : n % 2 = 1
    · rw [h1,if_pos (by decide)]; exact h.word _ _
    · have : Nat.beq (n%2) 1 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact h1
      rw [this,if_neg (by simpa using h1)]; rfl

theorem word_bit {G : Type} [Group G] : ∀ (xs : List G) (i c : ℕ), i < xs.length →
    PC.word xs (2^i*(2*c+1)) = PC.word xs (2^i*(2*c)) * PC.word xs (2^i)
  | [],i,c,h => absurd h (Nat.not_lt_zero _)
  | x::xs,0,c,_ => by
    have h0 : PC.word xs 0 = 1 := PC.word_zero xs
    simp [PC.word,Nat.testBit_zero,Nat.shiftRight_one,Nat.add_div,h0,Nat.add_mod]
  | x::xs,i+1,c,h => by
    have hl := word_bit xs i c (Nat.lt_of_succ_lt_succ h)
    have e (m : ℕ) : PC.word (x::xs) (2^(i+1)*m) = PC.word xs (2^i*m) := by
      have h1 : 2^(i+1)*m = 2*(2^i*m) := by ring
      rw [h1]; simp [PC.word,Nat.testBit_zero,Nat.shiftRight_one]
    have e1 := e 1
    rw [mul_one,mul_one] at e1
    rw [e,e,e1,hl]

/-- Zwei halbe Tafeln für acht Erzeuger: Zeilen 0–15 für b, 16–31 für 16b. -/
def lk (T row a : ℕ) : ℕ := (T >>> (8*(256*row+a%256))) % 256
def tmul (T a b : ℕ) : ℕ := lk T (b%16) (lk T (16+b/16%16) a)

/-- C k i: Code von x_k x_i für i ≥ k. -/
def tabOk (rs : Code) (T : ℕ) (C : List (List ℕ)) : Bool :=
  Nat.beq rs.length 8 && ((List.range 256).all (fun a => Nat.beq (lk T 0 a) a && Nat.beq (lk T 16 a) a) &&
  ((List.range 8).all (fun k => (List.range (8-k)).all fun i => Nat.beq ((C.getD k []).getD i 0) (PC.mul rs (2^k) (2^(k+i)))) &&
  ((List.range 8).all (fun k => (List.range (2^(7-k))).all fun c => Nat.beq (tmul T (2^k*(2*c)) (2^k)) (2^k*(2*c+1)) &&
    (List.range (8-k)).all fun i => let z := (C.getD k []).getD i 0
      Nat.beq (2^k*(z/2^k)) z && Nat.beq (tmul T (2^k*(2*c+1)) (2^(k+i))) (tmul T (2^k*(2*c)) (2^k*(2*(z/2^k/2))) + 2^k*(z/2^k%2))) &&
  ((List.range 8).all (fun k => (List.range (2^(8-k))).all fun c => (List.range (8-k)).all fun i => Nat.beq (tmul T (2^k*c) (2^(k+i)) % 2^k) 0) &&
  (List.range 2).all fun h => (List.range 4).all fun i => (List.range (2^(3-i))).all fun c => (List.range 256).all fun a =>
      Nat.beq (lk T (16*h+2^i*(2*c+1)) a) (lk T (16*h+2^i) (lk T (16*h+2^i*(2*c)) a))))))

theorem tab_rule {T : ℕ} {C : List (List ℕ)} (hb8 : Bounded rs) (hp : PC.Presents rs xs) (h : tabOk rs T C = true) : Rule rs xs (tmul T) := by
  simp only [tabOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
  obtain ⟨h8,h0,hC,hgen,hdiv,hcomp⟩ := h
  have hl := Relations.length hp.rels
  have hlk (row a : ℕ) : lk T row a < 256 := Nat.mod_lt _ (by decide)
  have hmod (row a : ℕ) : lk T row (a%256) = lk T row a := by rw [lk,lk,Nat.mod_mod]
  -- Zerlegung nach dem niedrigsten Bit
  have split (b : ℕ) (hb : 0 < b) : ∃ i c, b = 2^i*(2*c+1) := by
    obtain ⟨i,d,hd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb.ne'
    obtain ⟨c,rfl⟩ := hd
    exact ⟨i,c,rfl⟩
  have bnd {i c n : ℕ} (h : 2^i*(2*c+1) < 2^n) : i < n ∧ c < 2^(n-1-i) := by
    have hi : i < n := by
      by_contra hn
      have : 2^n ≤ 2^i := Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt hn)
      nlinarith [Nat.two_pow_pos i]
    refine ⟨hi,?_⟩
    by_contra hn
    have h2 : 2^(n-1-i) ≤ c := Nat.le_of_not_lt hn
    have h3 : 2^n = 2^i*(2*2^(n-1-i)) := by rw [← pow_succ',← pow_add]; congr 1; omega
    have h4 : 2^i*(2*2^(n-1-i)) ≤ 2^i*(2*c+1) := Nat.mul_le_mul_left _ (by omega)
    omega
  -- Aussage für Vielfache von 2^k
  let P (k : ℕ) : Prop := ∀ a < 256, 2^k ∣ a → ∀ b < 256, 2^k ∣ b → PC.word xs (tmul T a b) = PC.word xs a * PC.word xs b ∧ 2^k ∣ tmul T a b
  have ofGen (k : ℕ) (hk : k ≤ 8) (hg : ∀ a < 256, 2^k ∣ a → ∀ i, k ≤ i → i < 8 → PC.word xs (tmul T a (2^i)) = PC.word xs a * PC.word xs (2^i) ∧ 2^k ∣ tmul T a (2^i)) : P k := by
    -- Zeile für eine Hälfte
    have half (h : ℕ) (hh : h < 2) : ∀ b < 16, 2^k ∣ 16^h*b → ∀ a < 256, 2^k ∣ a →
        PC.word xs (lk T (16*h+b) a) = PC.word xs a * PC.word xs (16^h*b) ∧ 2^k ∣ lk T (16*h+b) a := by
      intro b
      induction b using Nat.strong_induction_on with
      | _ b ih =>
        intro hb hkb a ha hka
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · have : lk T (16*h+0) a = a := by
            rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
            · exact (h0 a ha).1
            · exact (h0 a ha).2
          rw [this,Nat.mul_zero,PC.word_zero,mul_one]; exact ⟨rfl,hka⟩
        · obtain ⟨i,c,rfl⟩ := split b hpos
          obtain ⟨hi,hc⟩ := bnd (n := 4) hb
          have e16 : 16^h = 2^(4*h) := by rw [pow_mul]; norm_num
          have hki : k ≤ 4*h+i := by
            rw [e16,← mul_assoc,← pow_add] at hkb
            have h1 : Nat.Coprime (2^k) (2*c+1) := Nat.Coprime.pow_left _ (by simp)
            exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp (h1.dvd_of_dvd_mul_right hkb)
          have gen (a : ℕ) (ha : a < 256) (hka : 2^k ∣ a) : PC.word xs (lk T (16*h+2^i) a) = PC.word xs a * PC.word xs (2^(4*h+i)) ∧ 2^k ∣ lk T (16*h+2^i) a := by
            have h3 := hg a ha hka (4*h+i) hki (by omega)
            have : tmul T a (2^(4*h+i)) = lk T (16*h+2^i) a := by
              rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
              · have hlt : 2^i < 16 := by have := Nat.pow_lt_pow_right (a := 2) one_lt_two hi; simpa using this
                rw [show 4*0+i = i by omega,show 16*0+2^i = 2^i by omega,tmul,Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt]
                change lk T (2^i) (lk T 16 a) = _
                rw [(h0 a ha).2]
              · have hlt : 2^i < 16 := by have := Nat.pow_lt_pow_right (a := 2) one_lt_two hi; simpa using this
                have h5 : 2^(4*1+i) = 16*2^i := by rw [pow_add]; norm_num
                rw [tmul,h5,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by decide),Nat.mod_eq_of_lt hlt]
                exact (h0 _ (hlk _ _)).1
            rwa [this] at h3
          have hlow : 2^k ∣ 16^h*(2^i*(2*c)) := by
            rw [e16,← mul_assoc,← pow_add]; exact (pow_dvd_pow 2 hki).mul_right _
          obtain ⟨h5,h6⟩ := ih (2^i*(2*c)) (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos i))
            ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans_lt hb) hlow a ha hka
          obtain ⟨h7,h8'⟩ := gen _ (hlk _ _) h6
          rw [hcomp h hh i hi c hc a ha]
          refine ⟨?_,h8'⟩
          rw [h7,h5,mul_assoc]
          congr 1
          have e2 (m : ℕ) : 16^h*(2^i*m) = 2^(4*h+i)*m := by rw [e16,← mul_assoc,← pow_add]
          rw [e2,e2,word_bit xs (4*h+i) c (by omega)]
    intro a ha hka b hb hkb
    have hb1 : b/16 < 16 := by omega
    have hs : b = 16*(b/16) + b%16 := (Nat.div_add_mod b 16).symm
    have d1 : 2^k ∣ 16^1*(b/16) ∧ 2^k ∣ 16^0*(b%16) := by
      rw [pow_one,pow_zero,one_mul]
      rcases Nat.le_total k 4 with h4 | h4
      · have h16 : 2^k ∣ 16 := pow_dvd_pow 2 h4
        have h9 := h16.mul_right (b/16)
        refine ⟨h9,?_⟩
        rw [hs] at hkb; exact (Nat.dvd_add_right h9).mp hkb
      · have h16 : 16 ∣ b := (pow_dvd_pow 2 h4).trans hkb
        have : b%16 = 0 := Nat.mod_eq_zero_of_dvd h16
        rw [this,Nat.mul_div_cancel' h16]; exact ⟨hkb,dvd_zero _⟩
    obtain ⟨h1,h2⟩ := half 1 (by decide) (b/16) hb1 d1.1 a ha hka
    obtain ⟨h3,h4⟩ := half 0 (by decide) (b%16) (Nat.mod_lt _ (by decide)) d1.2 _ (hlk _ _) h2
    have e : tmul T a b = lk T (16*0+b%16) (lk T (16*1+b/16) a) := by rw [tmul,Nat.mod_eq_of_lt hb1,Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    rw [e]
    refine ⟨?_,h4⟩
    rw [h3,h1,mul_assoc]; congr 1
    rw [pow_one,pow_zero,one_mul]
    conv_rhs => rw [hs]
    have key : ∀ q < 16, ∀ s < 16, PC.word xs (16*q) * PC.word xs s = PC.word xs (16*q+s) := by
      intro q hq s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro hs
        rcases Nat.eq_zero_or_pos s with rfl | hpos
        · rw [PC.word_zero,mul_one,Nat.add_zero]
        · obtain ⟨i,c,rfl⟩ := split s hpos
          obtain ⟨hi,-⟩ := bnd (n := 4) hs
          have e16 : 16*q = 2^i*(2*(2^(3-i)*q)) := by
            rw [← mul_assoc,← mul_assoc,← pow_succ,← pow_add]
            have : i+1+(3-i) = 4 := by omega
            rw [this]; norm_num
          have e3 : 16*q+2^i*(2*c+1) = 2^i*(2*(2^(3-i)*q+c)+1) := by rw [e16]; ring
          have e4 : 16*q+2^i*(2*c) = 2^i*(2*(2^(3-i)*q+c)) := by rw [e16]; ring
          rw [word_bit xs i c (by omega),e3,word_bit xs i _ (by omega),← e4,← mul_assoc,
            ih (2^i*(2*c)) (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos i)) ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans_lt hs)]
    exact key _ hb1 _ (Nat.mod_lt _ (by decide))
  have all : ∀ j ≤ 8, P (8-j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ofGen 8 le_rfl fun a _ _ i h1 h2 => ?_
      omega
    | succ j ih =>
      intro hj
      have hP := ih (by omega)
      obtain ⟨k,hk⟩ : ∃ k, k = 8-(j+1) := ⟨_,rfl⟩
      have hk1 : 8-j = k+1 := by omega
      rw [← hk]; rw [hk1] at hP
      have hk8 : k < 8 := by omega
      refine ofGen k hk8.le fun a ha hka i h1 h2 => ?_
      obtain ⟨n,rfl⟩ := hka
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h1
      have hn : n < 2^(8-k) := by
        have : 2^k*2^(8-k) = 256 := by rw [← pow_add,Nat.add_sub_cancel' hk8.le]; norm_num
        rw [← this] at ha; exact Nat.lt_of_mul_lt_mul_left ha
      refine ⟨?_,Nat.dvd_of_mod_eq_zero (hdiv k hk8 n hn i (by omega))⟩
      have h28 : 2^(8-k) = 2*2^(7-k) := by rw [← pow_succ']; congr 1; omega
      have p2 : 2^(k+i) < 256 := by have := Nat.pow_lt_pow_right (a := 2) one_lt_two h2; simpa using this
      obtain ⟨c,hc | hc⟩ := Nat.even_or_odd' n
      · subst hc
        have hc : c < 2^(7-k) := by omega
        have e : 2^k*(2*c) = 2^(k+1)*c := by rw [pow_succ]; ring
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [Nat.add_zero,(hgen k hk8 c hc).1,word_bit xs k c (by omega)]
        · exact (hP _ ha (e ▸ dvd_mul_right _ _) _ p2 (pow_dvd_pow 2 (by omega))).1
      · subst hc
        have hc : c < 2^(7-k) := by omega
        obtain ⟨g1,g2⟩ := (hgen k hk8 c hc).2 i (by omega)
        have g3 := hC k hk8 i (by omega)
        set z := (C.getD k []).getD i 0
        have e (c : ℕ) : 2^k*(2*c) = 2^(k+1)*c := by rw [pow_succ]; ring
        have hz : z < 256 := by
          have p3 : 2^k < 256 := by have := Nat.pow_lt_pow_right (a := 2) one_lt_two hk8; simpa using this
          have := hb8.mul_lt (a := 2^k) (b := 2^(k+i)) (by rw [h8]; exact p3) (by rw [h8]; exact p2)
          rw [h8] at this; rw [g3]; exact this
        have hz2 : 2^k*(2*(z/2^k/2)) ≤ z := by
          have := Nat.mul_div_le (z/2^k) 2
          calc _ ≤ 2^k*(z/2^k) := Nat.mul_le_mul_left _ this
            _ ≤ z := Nat.mul_div_le _ _
        have ha' : 2^k*(2*c) < 256 := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans_lt ha
        obtain ⟨w1,w2⟩ := hP _ ha' (e c ▸ dvd_mul_right _ _) _ (hz2.trans_lt hz) (e (z/2^k/2) ▸ dvd_mul_right _ _)
        have add (d t : ℕ) (hd : 2^(k+1) ∣ d) (ht : t < 2) : PC.word xs (d+2^k*t) = PC.word xs d * PC.word xs (2^k*t) := by
          obtain ⟨d,rfl⟩ := hd
          rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
          · rw [Nat.mul_zero,Nat.add_zero,PC.word_zero,mul_one]
          · have : 2^(k+1)*d + 2^k*1 = 2^k*(2*d+1) := by rw [pow_succ]; ring
            rw [this,word_bit xs k d (by omega),e d,Nat.mul_one]
        rw [g2,add _ _ w2 (Nat.mod_lt _ two_pos),w1,mul_assoc,← add _ _ (e (z/2^k/2) ▸ dvd_mul_right _ _) (Nat.mod_lt _ two_pos),← Nat.mul_add,Nat.div_add_mod,g1,g3,
          Relations.word_mul hp.rels,word_bit xs k c (by omega),mul_assoc]
  have h9 := all 8 le_rfl
  refine ⟨fun a b => by rw [h8]; exact hlk _ _,fun a b => ?_⟩
  have := (h9 (a%256) (Nat.mod_lt _ (by decide)) (one_dvd _) (b%256) (Nat.mod_lt _ (by decide)) (one_dvd _)).1
  have wm (n : ℕ) : PC.word xs (n%256) = PC.word xs n := by have := Relations.word_mod_code hp.rels n; rwa [h8] at this
  have e : tmul T (a%256) (b%256) = tmul T a b := by
    have e1 : b%256%16 = b%16 := Nat.mod_mod_of_dvd _ (by decide)
    have e2 : b%256/16%16 = b/16%16 := by omega
    rw [tmul,tmul,hmod,e1,e2]
  rwa [e,wm,wm] at this

/-! ### Rechnen mit Umkehrbildern -/

/-- e listet die Codes von g⁻¹(x_i). -/
def Im (xs : List Q) (e : List ℕ) (g : Q ≃* Q) : Prop := xs.map g.symm = e.map (PC.word xs)

def mulE (m : ℕ → ℕ → ℕ) (e e' : List ℕ) : List ℕ := e.map (ev m e')
def idE (r : ℕ) : List ℕ := (List.range r).map (2^·)
def prE (r : ℕ) (m : ℕ → ℕ → ℕ) (es : List (List ℕ)) : List ℕ → List ℕ
  | [] => idE r
  | i::w => mulE m (es.getD i (idE r)) (prE r m es w)
def powE (r : ℕ) (m : ℕ → ℕ → ℕ) (e : List ℕ) : ℕ → List ℕ
  | 0 => idE r
  | n+1 => mulE m (powE r m e n) e
def eqL : List ℕ → List ℕ → Bool
  | [],[] => true
  | a::l,b::m => Nat.beq a b && eqL l m
  | _,_ => false

theorem eqL_eq : ∀ {l m : List ℕ}, eqL l m = true → l = m
  | [],[],_ => rfl
  | [],_::_,h => absurd h Bool.false_ne_true
  | _::_,[],h => absurd h Bool.false_ne_true
  | a::l,b::m,h => by
    rw [eqL,Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1,eqL_eq h.2]

/-- Relationen an einer Bilderliste. -/
def chk (m : ℕ → ℕ → ℕ) : Code → List ℕ → Bool
  | [],[] => true
  | r::rs,x::xs => chk m rs xs && (Nat.beq (m x x) (ev m xs r.sq) && eqL (xs.map (m x)) (r.images.map fun v => m (ev m xs v) x))
  | _,_ => false

theorem chk_rel {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) : ∀ (ss : Code) (ys : List ℕ), chk m ss ys = true → Relations ss (ys.map (PC.word xs))
  | [],[],_ => trivial
  | [],_::_,h => absurd h Bool.false_ne_true
  | _::_,[],h => absurd h Bool.false_ne_true
  | r::ss,y::ys,h => by
    simp only [chk,Bool.and_eq_true] at h
    refine ⟨chk_rel hm ss ys h.1,?_,?_⟩
    · rw [pow_two,← hm.word,Nat.eq_of_beq_eq_true h.2.1,hm.ev]
    · have h1 := congrArg (List.map fun n => PC.word xs n * (PC.word xs y)⁻¹) (eqL_eq h.2.2)
      simp only [List.map_map] at h1 ⊢
      refine Eq.trans (List.map_congr_left fun n _ => ?_) (h1.trans (List.map_congr_left fun n _ => ?_))
      · simp only [Function.comp_apply,hm.word]
      · simp only [Function.comp_apply,hm.word,hm.ev,mul_inv_cancel_right]

section
variable (hp : PC.Presents rs xs) {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m)

include hp in
theorem idE_word : (idE rs.length).map (PC.word xs) = xs := by
  have hl := Relations.length hp.rels
  apply List.ext_getElem (by simp [idE,hl])
  intro i h1 h2
  simp only [idE,List.getElem_map,List.getElem_range]
  exact PC.word_single xs i h2

include hm in
theorem img_word {β : Q → Q} (hβ : ∀ x y, β (x*y) = β x * β y) {e : List ℕ} (h : xs.map β = e.map (PC.word xs)) (n : ℕ) :
    β (PC.word xs n) = PC.word xs (ev m e n) := by
  rw [hm.ev,← h]; exact (PC.word_map (MonoidHom.mk' β hβ) xs n).symm

include hm in
theorem map_img {β γ : Q ≃* Q} {e e' : List ℕ} (h : xs.map β = e.map (PC.word xs)) (h' : xs.map γ = e'.map (PC.word xs)) :
    xs.map (β*γ : Q ≃* Q) = (e'.map (ev m e)).map (PC.word xs) := by
  have h1 : xs.map (β*γ : Q ≃* Q) = (xs.map γ).map β := by rw [List.map_map]; rfl
  rw [h1,h',List.map_map,List.map_map]
  exact List.map_congr_left fun n _ => img_word hm (map_mul β) h n

include hp hm in
theorem auto_of (a b : List ℕ) (ha : chk m rs a = true) (hb : chk m rs b = true)
    (hab : a.map (ev m b) = idE rs.length) (hba : b.map (ev m a) = idE rs.length) :
    ∃ α : Q ≃* Q, xs.map α = a.map (PC.word xs) ∧ xs.map α.symm = b.map (PC.word xs) := by
  let f := hp.lift (chk_rel hm _ _ ha)
  let g := hp.lift (chk_rel hm _ _ hb)
  have hf : xs.map f = a.map (PC.word xs) := hp.map_lift _
  have hg : xs.map g = b.map (PC.word xs) := hp.map_lift _
  have key {f g : Q →* Q} {a b : List ℕ} (hf : xs.map f = a.map (PC.word xs)) (hg : xs.map g = b.map (PC.word xs))
      (h : a.map (ev m b) = idE rs.length) : g.comp f = MonoidHom.id Q := by
    apply hp.hom_ext_map
    have : xs.map (g.comp f) = (xs.map f).map g := by rw [List.map_map]; rfl
    rw [this,hf,List.map_map]
    have : a.map (g ∘ PC.word xs) = (a.map (ev m b)).map (PC.word xs) := by
      rw [List.map_map]; exact List.map_congr_left fun n _ => img_word hm (map_mul g) hg n
    rw [this,h,idE_word hp]; exact (List.map_id xs).symm
  exact ⟨MonoidHom.toMulEquiv f g (key hf hg hab) (key hg hf hba),hf,hg⟩

include hm in
theorem Im.mul {e e' : List ℕ} {g g' : Q ≃* Q} (h : Im xs e g) (h' : Im xs e' g') : Im xs (mulE m e e') (g*g') :=
  map_img hm (β := g'.symm) (γ := g.symm) h' h

include hp

theorem Im.id : Im xs (idE rs.length) 1 := by
  rw [Im,idE_word hp]; exact List.map_id xs

theorem Im.eq {e : List ℕ} {g g' : Q ≃* Q} (h : Im xs e g) (h' : Im xs e g') : g = g' := by
  have : g.symm = g'.symm := images_ext hp (h.trans h'.symm)
  rw [← g.symm_symm,this,g'.symm_symm]

include hm

theorem Im.pow {e : List ℕ} {g : Q ≃* Q} (h : Im xs e g) : ∀ n, Im xs (powE rs.length m e n) (g^n)
  | 0 => by rw [pow_zero]; exact Im.id hp
  | n+1 => by rw [pow_succ]; exact (Im.pow h n).mul hm h

theorem Im.pr {es : List (List ℕ)} {gs : List (Q ≃* Q)} (h : List.Forall₂ (Im xs) es gs) :
    ∀ w, ∃ g ∈ cl gs, Im xs (prE rs.length m es w) g
  | [] => ⟨1,one_mem _,Im.id hp⟩
  | i::w => by
    obtain ⟨g,hg,h1⟩ := Im.pr h w
    have hl := h.length_eq
    by_cases hi : i < es.length
    · have h2 := List.Forall₂.get h hi (hl ▸ hi)
      refine ⟨gs[i]'(hl ▸ hi)*g,mul_mem (Subgroup.subset_closure (List.getElem_mem _)) hg,?_⟩
      have : es.getD i (idE rs.length) = es[i] := by simp [List.getD_eq_getElem?_getD,hi]
      rw [prE,this]; exact Im.mul hm h2 h1
    · refine ⟨1*g,by rwa [one_mul],?_⟩
      have : es.getD i (idE rs.length) = idE rs.length := by simp [List.getD_eq_getElem?_getD,Nat.le_of_not_lt hi]
      rw [prE,this]; exact (Im.id hp).mul hm h1

/-- Kettenstufe: Umkehrbilder, Bilder, Primzahl, Wörter für Potenz und Konjugierte. -/
def chainOk (rs : Code) (m : ℕ → ℕ → ℕ) : List (List ℕ × List ℕ × ℕ × List (List ℕ)) → Bool
  | [] => true
  | (e,f,p,ws)::l => chainOk rs m l && ((chk m rs e && (chk m rs f && (eqL (mulE m e f) (idE rs.length) && eqL (mulE m f e) (idE rs.length)))) &&
      ((Nat.beq p 2 || Nat.beq p 3) && (eqL (powE rs.length m e p) (prE rs.length m (l.map Prod.fst) (ws.getD 0 [])) &&
        (List.range l.length).all fun i => eqL (mulE m e ((l.map Prod.fst).getD i [])) (mulE m (prE rs.length m (l.map Prod.fst) (ws.getD (i+1) [])) e))))

theorem chain_prim : ∀ l : List (List ℕ × List ℕ × ℕ × List (List ℕ)), chainOk rs m l = true →
    ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun t g => Im xs t.1 g.1 ∧ t.2.2.1 = g.2) l gs ∧ Prim gs
  | [],_ => ⟨[],.nil,trivial⟩
  | (e,f,p,ws)::l,h => by
    simp only [chainOk,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
    obtain ⟨h0,⟨h1,h2,h3,h4⟩,h5,h6,h7⟩ := h
    obtain ⟨gs,a1,a2⟩ := chain_prim l h0
    obtain ⟨α,b1,b2⟩ := auto_of hp hm e f h1 h2 (eqL_eq h3) (eqL_eq h4)
    have hg : Im xs e α.symm := b1
    have hes : List.Forall₂ (Im xs) (l.map Prod.fst) (gs.map Prod.fst) := by
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]; exact a1.imp fun _ _ h => h.1
    refine ⟨(α.symm,p)::gs,.cons ⟨hg,rfl⟩ a1,prim_cons a2 ?_ ?_ ?_⟩
    · rcases h5 with rfl | rfl <;> decide
    · obtain ⟨g,c1,c2⟩ := Im.pr hp hm hes (ws.getD 0 [])
      rw [← eqL_eq h6] at c2
      rw [(hg.pow hp hm p).eq hp c2]; exact c1
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hk
      have hi' : i < (l.map Prod.fst).length := hes.length_eq ▸ hi
      have h8 := List.Forall₂.get hes hi' hi
      obtain ⟨g,c1,c2⟩ := Im.pr hp hm hes (ws.getD (i+1) [])
      have h9 := eqL_eq (h7 i (by simpa using hi'))
      have hd : (l.map Prod.fst).getD i [] = (l.map Prod.fst)[i] := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']; rfl
      rw [hd] at h9
      have h10 := Im.mul hm hg h8
      have h11 := Im.mul hm c2 hg
      have h9' : mulE m e (l.map Prod.fst)[i] = _ := h9
      change Im xs (mulE m e (l.map Prod.fst)[i]) _ at h10
      rw [h9'] at h10
      have := h10.eq hp h11
      change α.symm * (gs.map Prod.fst)[i] * (α.symm)⁻¹ ∈ _
      have h12 : α.symm * (gs.map Prod.fst)[i] = g * α.symm := this
      rw [h12,mul_inv_cancel_right]; exact c1

end

/-! ### Vollständigkeit -/

def wc (m : ℕ → ℕ → ℕ) (e w : List ℕ) : ℕ := w.foldl (fun a i => m a (e.getD i 0)) 0
def agr (m : ℕ → ℕ → ℕ) (e e' : List ℕ) (t : List ℕ × List ℕ) : Bool :=
  Bool.xor (Nat.beq (wc m e t.1) (wc m e t.2)) (Nat.beq (wc m e' t.1) (wc m e' t.2))

theorem wc_word {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (e w : List ℕ) :
    wc m e w < 2^rs.length ∧ PC.word xs (wc m e w) = (w.map fun i => PC.word xs (e.getD i 0)).prod := by
  have key : ∀ (w : List ℕ) (a : ℕ), a < 2^rs.length → w.foldl (fun a i => m a (e.getD i 0)) a < 2^rs.length ∧
      PC.word xs (w.foldl (fun a i => m a (e.getD i 0)) a) = PC.word xs a * (w.map fun i => PC.word xs (e.getD i 0)).prod := by
    intro w
    induction w with
    | nil => intro a ha; exact ⟨ha,by simp⟩
    | cons i w ih =>
      intro a _
      obtain ⟨h1,h2⟩ := ih (m a (e.getD i 0)) (hm.lt _ _)
      refine ⟨h1,?_⟩
      rw [List.foldl_cons,h2,hm.word,List.map_cons,List.prod_cons,mul_assoc]
  have := key w 0 (Nat.two_pow_pos _)
  rwa [PC.word_zero,one_mul] at this

theorem agr_auto {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) (α : Q ≃* Q) (e e' : List ℕ)
    (h : ∀ i, PC.word xs (e'.getD i 0) = α (PC.word xs (e.getD i 0))) (t : List ℕ × List ℕ) : agr m e e' t = false := by
  have hw (w : List ℕ) : PC.word xs (wc m e' w) = α (PC.word xs (wc m e w)) := by
    rw [(wc_word hm _ _).2,(wc_word hm _ _).2,map_list_prod,List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => h i
  have hu (d : List ℕ) : Nat.beq (wc m d t.1) (wc m d t.2) = true ↔ PC.word xs (wc m d t.1) = PC.word xs (wc m d t.2) := by
    rw [Nat.beq_eq]
    exact ⟨fun h => by rw [h],fun h => hp.unique (wc_word hm _ _).1 (wc_word hm _ _).1 h⟩
  have : Nat.beq (wc m e t.1) (wc m e t.2) = Nat.beq (wc m e' t.1) (wc m e' t.2) := by
    rw [Bool.eq_iff_iff,hu,hu,hw,hw,α.apply_eq_iff_eq]
  rw [agr,this,Bool.xor_self]

/-! ### Prüfungen auf Nebenklassen -/

/-- P₁ und P₂ als Endstücke. -/
structure Strata (xs : List Q) (d e : ℕ) : Prop where
  one : series Q 1 = lastGens xs d
  two : series Q 2 = lastGens xs e
  ld : d ≤ xs.length
  le : e ≤ xs.length

theorem mod_last [Finite Q] (hp : PC.Presents rs xs) {k : ℕ} (hk : k ≤ xs.length) (a b : ℕ) :
    PC.word xs a * (PC.word xs b)⁻¹ ∈ lastGens xs k ↔ a % 2^k = b % 2^k := by
  refine ⟨fun h => ?_,fun h => last_div xs k hk h⟩
  have hl := Relations.length hp.rels
  have h1 : PC.word xs a * (PC.word (xs.take k) b)⁻¹ ∈ lastGens xs k := by
    have h2 := (lastGens xs k).mul_mem h (word_in (xs.drop k) (lastGens xs k) (fun x hx => Subgroup.subset_closure hx) (b >>> k))
    have e : PC.word (xs.drop k) (b >>> k) = PC.word xs b * (PC.word (xs.take k) b)⁻¹ := by
      rw [word_split xs k b hk,mul_inv_cancel_right]
    rwa [e,mul_assoc,inv_mul_cancel_left] at h2
  obtain ⟨m,hm,hm0,h3⟩ := last_code hp k (hl ▸ hk) h1
  have hb := Nat.mod_lt b (Nat.two_pow_pos k)
  obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero hm0
  have hlen : (xs.take k).length = k := by rw [List.length_take,min_eq_left hk]
  have h4 : PC.word xs (2^k*u + b%2^k) = PC.word xs a := by
    have h5 : (2^k*u + b%2^k) >>> k = u := by
      rw [Nat.shiftRight_eq_div_pow,Nat.mul_add_div (Nat.two_pow_pos k),Nat.div_eq_of_lt hb,Nat.add_zero]
    have h6 : (2^k*u) >>> k = u := by rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
    have h7 : PC.word xs (2^k*u) = PC.word (xs.drop k) u := by
      rw [word_split xs k _ hk,h6,word_low (xs.take k) (2^k*u) 0 (by rw [hlen,Nat.mul_mod_right,Nat.zero_mod]),PC.word_zero,mul_one]
    rw [word_split xs k _ hk,h5,word_low (xs.take k) (2^k*u + b%2^k) b (by rw [hlen,Nat.mul_add_mod,Nat.mod_mod]),← h7,h3,inv_mul_cancel_right]
  have hlt : 2^k*u + b%2^k < 2^rs.length := by
    have e : 2^rs.length = 2^k*2^(rs.length-k) := by rw [← pow_add]; congr 1; omega
    rw [e] at hm ⊢
    have := Nat.lt_of_mul_lt_mul_left hm
    calc _ < 2^k*u+2^k := by omega
      _ = 2^k*(u+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have h8 : a % 2^rs.length = 2^k*u + b%2^k :=
    hp.unique (Nat.mod_lt _ (Nat.two_pow_pos _)) hlt (by rw [Relations.word_mod_code hp.rels,h4])
  rw [← Nat.mod_mod_of_dvd a (pow_dvd_pow 2 (hl ▸ hk)),h8,Nat.mul_add_mod,Nat.mod_mod]

/-- Vergleich zweier Wörter modulo 2^k. -/
def agrV (m : ℕ → ℕ → ℕ) (k : ℕ) (e e' : List ℕ) (t : List ℕ × List ℕ) : Bool :=
  Bool.xor (Nat.beq (wc m e t.1 % 2^k) (wc m e t.2 % 2^k)) (Nat.beq (wc m e' t.1 % 2^k) (wc m e' t.2 % 2^k))
def evenW (w : List ℕ) : Bool := w.all fun i => Nat.beq (w.count i % 2) 0
/-- Erlaubt: beliebige Wörter modulo P₁, Wörter mit geraden Vielfachheiten modulo P₂. -/
def fitV (d e : ℕ) (t : ℕ × (List ℕ × List ℕ)) : Bool := Nat.beq t.1 d || (Nat.beq t.1 e && (evenW t.2.1 && evenW t.2.2))

theorem prod_shift {K : Type} [Group K] (f z : ℕ → K) (hz : ∀ i g, g * z i = z i * g) : ∀ w : List ℕ,
    (w.map fun i => f i * z i).prod = (w.map f).prod * (w.map z).prod
  | [] => by simp
  | i::w => by
    simp only [List.map_cons,List.prod_cons]
    rw [prod_shift f z hz w,mul_assoc,mul_assoc]; congr 1
    rw [← mul_assoc,← mul_assoc,hz i]

theorem prod_even {K : Type} [Group K] (z : ℕ → K) (hz : ∀ i g, g * z i = z i * g) (h2 : ∀ i, z i * z i = 1) (w : List ℕ) (hw : evenW w = true) :
    (w.map z).prod = 1 := by
  let z' (i : ℕ) : Subgroup.center K := ⟨z i,Subgroup.mem_center_iff.mpr (hz i)⟩
  have h : (w.map z').prod = 1 := by
    letI : CommGroup (Subgroup.center K) := { (inferInstance : Group (Subgroup.center K)) with mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }
    refine (Finset.prod_list_map_count w z').trans ?_
    refine Finset.prod_eq_one fun i hi => ?_
    have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.mp hw i (List.mem_toFinset.mp hi))
    obtain ⟨c,hc⟩ := Nat.dvd_of_mod_eq_zero h1
    have h3 : z' i ^ 2 = 1 := Subtype.ext (by rw [pow_two]; exact h2 i)
    rw [hc,pow_mul,h3,one_pow]
  have := congrArg (Subgroup.center K).subtype h
  rwa [map_list_prod,List.map_map,map_one] at this

theorem agrV_auto [Finite Q] {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) {d e' : ℕ} (hS : Strata xs d e') (α : Q ≃* Q) (e f : List ℕ)
    (h : ∀ i, (PC.word xs (f.getD i 0))⁻¹ * α (PC.word xs (e.getD i 0)) ∈ series Q 1) (t : ℕ × (List ℕ × List ℕ)) (ht : fitV d e' t = true) :
    agrV m t.1 e f t.2 = false := by
  -- Reihenglied zur Stufe
  obtain ⟨j,hj,hk,hw⟩ : ∃ j, series Q j = lastGens xs t.1 ∧ t.1 ≤ xs.length ∧
      ∀ w, w = t.2.1 ∨ w = t.2.2 → (QuotientGroup.mk' (series Q j)) (α (PC.word xs (wc m e w))) = QuotientGroup.mk' (series Q j) (PC.word xs (wc m f w)) := by
    have base (j : ℕ) (w : List ℕ) (hz : ∀ i g, g * (QuotientGroup.mk' (series Q j)) ((PC.word xs (f.getD i 0))⁻¹ * α (PC.word xs (e.getD i 0))) =
        (QuotientGroup.mk' (series Q j)) ((PC.word xs (f.getD i 0))⁻¹ * α (PC.word xs (e.getD i 0))) * g)
        (h1 : (w.map fun i => (QuotientGroup.mk' (series Q j)) ((PC.word xs (f.getD i 0))⁻¹ * α (PC.word xs (e.getD i 0)))).prod = 1) :
        (QuotientGroup.mk' (series Q j)) (α (PC.word xs (wc m e w))) = QuotientGroup.mk' (series Q j) (PC.word xs (wc m f w)) := by
      rw [(wc_word hm _ _).2,(wc_word hm _ _).2,map_list_prod,map_list_prod,map_list_prod,List.map_map,List.map_map,List.map_map]
      have := prod_shift (fun i => QuotientGroup.mk' (series Q j) (PC.word xs (f.getD i 0))) _ hz w
      rw [h1,mul_one] at this
      refine Eq.trans (congrArg List.prod (List.map_congr_left fun i _ => ?_)) this
      simp only [Function.comp_apply,← map_mul,mul_inv_cancel_left]
    simp only [fitV,Bool.or_eq_true,Bool.and_eq_true] at ht
    rcases ht with ht | ⟨ht,h1,h2⟩
    · have ht := Nat.eq_of_beq_eq_true ht
      have one (i : ℕ) : QuotientGroup.mk' (series Q 1) ((PC.word xs (f.getD i 0))⁻¹ * α (PC.word xs (e.getD i 0))) = 1 := (QuotientGroup.eq_one_iff _).mpr (h i)
      refine ⟨1,by rw [ht]; exact hS.one,ht ▸ hS.ld,fun w _ => base 1 w (fun i g => by rw [one,one_mul,mul_one]) ?_⟩
      simp only [one]
      exact List.prod_eq_one fun x hx => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
    · have ht := Nat.eq_of_beq_eq_true ht
      refine ⟨2,by rw [ht]; exact hS.two,ht ▸ hS.le,fun w hw => ?_⟩
      have c (i : ℕ) (g : Q ⧸ series Q 2) : g * (QuotientGroup.mk' (series Q 2)) ((PC.word xs (f.getD i 0))⁻¹ * α (PC.word xs (e.getD i 0))) =
          (QuotientGroup.mk' (series Q 2)) ((PC.word xs (f.getD i 0))⁻¹ * α (PC.word xs (e.getD i 0))) * g := by
        obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ g
        have h3 : ⁅_,g⁆ ∈ series Q 2 := br_mem (h i) g
        have h4 := (QuotientGroup.eq_one_iff (N := series Q 2) _).mpr h3
        change QuotientGroup.mk' (series Q 2) _ = 1 at h4
        rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at h4
        exact h4.symm
      refine base 2 w c (prod_even _ c (fun i => ?_) w (by rcases hw with rfl | rfl <;> assumption))
      rw [← map_mul,← pow_two]
      exact (QuotientGroup.eq_one_iff (N := series Q 2) _).mpr (sq_mem (h i))
  have heq (e : List ℕ) : Nat.beq (wc m e t.2.1 % 2^t.1) (wc m e t.2.2 % 2^t.1) = true ↔
      QuotientGroup.mk' (series Q j) (PC.word xs (wc m e t.2.1)) = QuotientGroup.mk' (series Q j) (PC.word xs (wc m e t.2.2)) := by
    rw [Nat.beq_eq,← mod_last hp hk,← hj,← mul_inv_eq_one,← map_inv,← map_mul]
    exact (QuotientGroup.eq_one_iff _).symm
  have hα (x : Q) : QuotientGroup.mk' (series Q j) (α x) = 1 ↔ QuotientGroup.mk' (series Q j) x = 1 := by
    have h5 (y : Q) : QuotientGroup.mk' (series Q j) y = 1 ↔ y ∈ series Q j := QuotientGroup.eq_one_iff y
    rw [h5,h5]
    have : (series Q j).map α.toMonoidHom = series Q j := series_iso α j
    conv_lhs => rw [← this]
    exact Subgroup.mem_map_iff_mem (f := α.toMonoidHom) α.injective
  have : Nat.beq (wc m e t.2.1 % 2^t.1) (wc m e t.2.2 % 2^t.1) = Nat.beq (wc m f t.2.1 % 2^t.1) (wc m f t.2.2 % 2^t.1) := by
    rw [Bool.eq_iff_iff,heq,heq,← hw _ (.inl rfl),← hw _ (.inr rfl)]
    rw [← mul_inv_eq_one,← map_inv,← map_mul,← hα,← mul_inv_eq_one (b := QuotientGroup.mk' (series Q j) (α (PC.word xs (wc m e t.2.2)))),← map_inv,← map_mul,← map_inv,← map_mul]
  rw [agrV,this,Bool.xor_self]

def im (m : ℕ → ℕ → ℕ) (r : ℕ) (S : List (List ℕ)) : List ℕ → List ℕ
  | [] => idE r
  | i::w => (im m r S w).map (ev m (S.getD i []))

theorem im_mem {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) (S : List (List ℕ)) (H : Subgroup (Q ≃* Q))
    (hS : ∀ s ∈ S, ∃ α ∈ H, xs.map α = s.map (PC.word xs)) : ∀ (w : List ℕ), (∀ i ∈ w, i < S.length) →
    ∃ α ∈ H, xs.map α = (im m rs.length S w).map (PC.word xs)
  | [],_ => ⟨1,H.one_mem,by rw [im,idE_word hp]; exact List.map_id xs⟩
  | i::w,hw => by
    obtain ⟨β,hβ,hb⟩ := im_mem hm hp S H hS w fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hi := hw i List.mem_cons_self
    obtain ⟨α,hα,ha⟩ := hS S[i] (List.getElem_mem hi)
    have hg : S.getD i [] = S[i] := by simp [List.getD_eq_getElem?_getD,hi]
    exact ⟨α*β,H.mul_mem hα hβ,by rw [im,hg]; exact map_img hm ha hb⟩

abbrev VT := List (ℕ × (List ℕ × List ℕ))

def killV (m : ℕ → ℕ → ℕ) (e : List ℕ) (ts : List (ℕ × (List ℕ × List ℕ))) : Bool := ts.any fun t => agrV m t.1 (idE e.length) e t.2

/-- Suche auf Nebenklassen: Prüfungen vs nach Länge geordnet. -/
def killD (r d : ℕ) (m : ℕ → ℕ → ℕ) (vs : List VT) : ℕ → List ℕ → Bool
  | 0,_ => false
  | n+1,e => killV m e (vs.getD e.length []) || (Nat.blt e.length r && (List.range (2^d)).all fun v => killD r d m vs n (e++[v]))

/-- Kein Automorphismus hat auf den ersten Erzeugern die Bilder e. -/
def dead (r d : ℕ) (m : ℕ → ℕ → ℕ) (vs : List VT) : List ℕ → List (List (List ℕ × List ℕ)) → Bool
  | _,[] => false
  | e,ts::tss => (ts.any fun t => agr m (idE e.length) e t) ||
      (Nat.blt e.length r && (List.range (2^d)).all fun v => killD r d m vs d (e++[v]) ||
        (List.range (2^(r-d))).all fun u => dead r d m vs (e++[v+2^d*u]) tss)

theorem killV_sound [Finite Q] {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) {d e' : ℕ} (hS : Strata xs d e') (α : Q ≃* Q)
    (e : List ℕ) (ts : List (ℕ × (List ℕ × List ℕ))) (ht : ts.all (fitV d e') = true)
    (h : ∀ i, (h : i < e.length) → (PC.word xs e[i])⁻¹ * α (PC.word xs (2^i)) ∈ series Q 1) : killV m e ts = false := by
  rw [killV,List.any_eq_false]
  intro t h1
  rw [Bool.not_eq_true,idE]
  refine agrV_auto hm hp hS α _ _ (fun i => ?_) t (List.all_eq_true.mp ht t h1)
  by_cases hi : i < e.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
    exact h i hi
  · simp [List.getD_eq_getElem?_getD,Nat.le_of_not_lt hi,PC.word_zero]

theorem getP {α : Type} (P : ℕ → α → Prop) {e : List α} {z : α} (h1 : ∀ i, (hi : i < e.length) → P i e[i]) (h2 : P e.length z) :
    ∀ i, (hi : i < (e++[z]).length) → P i (e++[z])[i] := by
  intro i hi
  rcases Nat.lt_or_ge i e.length with h3 | h3
  · rw [List.getElem_append_left h3]; exact h1 i h3
  · have : i = e.length := by simp at hi; omega
    subst this
    rw [List.getElem_append_right (le_refl _)]; simpa using h2

theorem coset_in [Finite Q] {d e' : ℕ} (hS : Strata xs d e') {n : ℕ} {y : Q} (hw : PC.word xs n = y) : (PC.word xs (n%2^d))⁻¹ * y ∈ series Q 1 := by
  rw [← hw]
  have h3 := last_div xs d hS.ld (n := n) (m := n%2^d) (Nat.mod_mod _ _).symm
  rw [← hS.one] at h3
  have h4 := (inferInstance : (series Q 1).Normal).conj_mem _ h3 (PC.word xs (n%2^d))⁻¹
  rwa [inv_inv,mul_assoc,mul_assoc,inv_mul_cancel,mul_one] at h4

theorem killD_sound [Finite Q] {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) {d e' : ℕ} (hS : Strata xs d e') (α : Q ≃* Q)
    (vs : List VT) (ht : (vs.all fun t => t.all (fitV d e')) = true) : ∀ (n : ℕ) (e : List ℕ),
    (∀ i, (h : i < e.length) → (PC.word xs e[i])⁻¹ * α (PC.word xs (2^i)) ∈ series Q 1) → killD rs.length d m vs n e = false
  | 0,_,_ => rfl
  | n+1,e,h => by
    rw [killD,Bool.or_eq_false_iff]
    constructor
    · refine killV_sound hm hp hS α e _ ?_ h
      by_cases hi : e.length < vs.length
      · have : vs.getD e.length [] = vs[e.length] := by simp [List.getD_eq_getElem?_getD,hi]
        rw [this]; exact List.all_eq_true.mp ht _ (List.getElem_mem hi)
      · have : vs.getD e.length [] = [] := by simp [List.getD_eq_getElem?_getD,Nat.le_of_not_lt hi]
        rw [this]; rfl
    · obtain ⟨n',hn'⟩ := hp.exists_word_eq (α (PC.word xs (2^e.length)))
      rw [Bool.and_eq_false_iff]; right
      rw [List.all_eq_false]
      refine ⟨n'%2^d,List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos d)),?_⟩
      rw [killD_sound hm hp hS α vs ht n _ (getP (fun i z => (PC.word xs z)⁻¹ * α (PC.word xs (2^i)) ∈ series Q 1) h (coset_in hS hn'))]
      exact Bool.false_ne_true

theorem dead_sound [Finite Q] {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) {d e' : ℕ} (hS : Strata xs d e') (α : Q ≃* Q)
    (vs : List VT) (ht : (vs.all fun t => t.all (fitV d e')) = true) : ∀ (tss : List (List (List ℕ × List ℕ))) (e : List ℕ),
    e.length ≤ rs.length → (∀ i, (h : i < e.length) → α (PC.word xs (2^i)) = PC.word xs e[i]) → dead rs.length d m vs e tss = false
  | [],_,_,_ => rfl
  | ts::tss,e,hl,h => by
    have hx := Relations.length hp.rels
    rw [dead,Bool.or_eq_false_iff]
    constructor
    · rw [List.any_eq_false]
      intro t _
      rw [Bool.not_eq_true,idE]
      refine agr_auto hm hp α _ _ (fun i => ?_) t
      by_cases hi : i < e.length
      · simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some]
        exact (h i hi).symm
      · simp [List.getD_eq_getElem?_getD,Nat.le_of_not_lt hi,PC.word_zero]
    · by_cases hlt : e.length < rs.length
      · obtain ⟨n',hn'⟩ := hp.exists_word_eq (α (PC.word xs (2^e.length)))
        obtain ⟨n,hn,hw⟩ : ∃ n < 2^rs.length, PC.word xs n = α (PC.word xs (2^e.length)) :=
          ⟨n' % 2^rs.length,Nat.mod_lt _ (Nat.two_pow_pos _),by rw [Relations.word_mod_code hp.rels,hn']⟩
        have hd : d ≤ rs.length := hx ▸ hS.ld
        have hu : n / 2^d < 2^(rs.length-d) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d),← pow_add,Nat.sub_add_cancel hd]; exact hn
        have h1 := dead_sound hm hp hS α vs ht tss (e++[n%2^d+2^d*(n/2^d)]) (by simpa using hlt)
          (getP (fun i z => α (PC.word xs (2^i)) = PC.word xs z) h (by rw [Nat.mod_add_div]; exact hw.symm))
        have h2 := killD_sound hm hp hS α vs ht d _ (getP (fun i z => (PC.word xs z)⁻¹ * α (PC.word xs (2^i)) ∈ series Q 1)
            (fun i hi => by rw [h i hi,inv_mul_cancel]; exact one_mem _) (coset_in hS hw))
        rw [Bool.and_eq_false_iff]; right
        rw [List.all_eq_false]
        refine ⟨_,List.mem_range.mpr (Nat.mod_lt n (Nat.two_pow_pos d)),?_⟩
        rw [h2,Bool.false_or,Bool.not_eq_true,List.all_eq_false]
        exact ⟨_,List.mem_range.mpr hu,by rw [h1]; exact Bool.false_ne_true⟩
      · rw [Bool.and_eq_false_iff]; left
        rw [← Bool.not_eq_true,Nat.blt_eq]; exact hlt

structure Lev where
  ws : List (List ℕ)
  us : List ℕ
  reps : List ℕ
  steps : List (ℕ × ℕ)
  tss : List (List (List ℕ × List ℕ))

def grow (m : ℕ → ℕ → ℕ) (S : List (List ℕ)) (us : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [],B => B
  | (n,i)::l,B => grow m S us l (bif B.testBit n && us.any (Nat.beq i) then B ||| 2^(ev m (S.getD i []) n) else B)

/-- Bahn über Wörter, tote Vertreter, Ausbreitung der toten Bilder mit den Erzeugern, die die ersten k festhalten. -/
def levelOk (r d : ℕ) (m : ℕ → ℕ → ℕ) (vs : List VT) (S : List (List ℕ)) (k : ℕ) (l : Lev) : Bool :=
  let R := l.ws.map (im m r S)
  l.ws.all (fun w => w.all (Nat.blt · S.length)) &&
  (R.all (fun r => (List.range k).all fun j => Nat.beq (r.getD j 0) (2^j)) &&
  (l.us.all (fun i => Nat.blt i S.length && (List.range k).all fun j => Nat.beq ((S.getD i []).getD j 0) (2^j)) &&
  (l.reps.all (fun n => Nat.blt n (2^r) && (killD r d m vs (d+1) (pre k n) || dead r d m vs (pre k n) l.tss)) &&
  Nat.beq (((R.foldr (fun (r : List ℕ) m => m ||| 2^(r.getD k 0)) 0) ||| grow m S l.us l.steps (l.reps.foldr (fun n m => m ||| 2^n) 0)) % 2^(2^r)) (2^(2^r)-1))))

theorem mask_mem (k n : ℕ) : ∀ R : List (List ℕ), (R.foldr (fun (r : List ℕ) m => m ||| 2^(r.getD k 0)) 0).testBit n = true → ∃ r ∈ R, r.getD k 0 = n
  | [],h => by simp at h
  | r::R,h => by
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨s,hs,h⟩ := mask_mem k n R h; exact ⟨s,List.mem_cons_of_mem _ hs,h⟩
    · exact ⟨r,List.mem_cons_self,by rw [Nat.testBit_two_pow] at h; exact of_decide_eq_true h⟩

theorem mask_mem' (n : ℕ) : ∀ R : List ℕ, (R.foldr (fun r m => m ||| 2^r) 0).testBit n = true → n ∈ R
  | [],h => by simp at h
  | r::R,h => by
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (mask_mem' n R h)
    · rw [Nat.testBit_two_pow] at h; exact of_decide_eq_true h ▸ List.mem_cons_self

theorem level_step [Finite Q] {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) {d e : ℕ} (hSt : Strata xs d e) (vs : List VT)
    (hvs : (vs.all fun t => t.all (fitV d e)) = true) (S : List (List ℕ)) (H : Subgroup (Q ≃* Q)) (hS : ∀ s ∈ S, ∃ α ∈ H, xs.map α = s.map (PC.word xs))
    (k : ℕ) (hkn : k < rs.length) (l : Lev)
    (h : levelOk rs.length d m vs S k l = true) (α : Q ≃* Q)
    (hfix : ∀ j < k, α (PC.word xs (2^j)) = PC.word xs (2^j)) :
    ∃ β ∈ H, ∀ j < k+1, (β⁻¹*α) (PC.word xs (2^j)) = PC.word xs (2^j) := by
  simp only [levelOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
  obtain ⟨h1,h2,h5,h6,h3⟩ := h
  have hl := Relations.length hp.rels
  have val {β : Q ≃* Q} {e : List ℕ} (he : xs.map β = e.map (PC.word xs)) (j : ℕ) (hj : j < rs.length) :
      β (PC.word xs (2^j)) = PC.word xs (e.getD j 0) := by
    have hj' : j < xs.length := hl ▸ hj
    have h5 := congrArg (fun l => l[j]?) he
    have hlen : j < e.length := by
      have := congrArg List.length he
      simp only [List.length_map] at this
      exact this ▸ hj'
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hlen,
      Option.map_some,Option.some.injEq] at h5
    rw [PC.word_single xs j hj',h5]
    simp [List.getD_eq_getElem?_getD,hlen]
  -- tote Bilder
  let Bad (n : ℕ) : Prop := ∀ α : Q ≃* Q, (∀ j < k, α (PC.word xs (2^j)) = PC.word xs (2^j)) → α (PC.word xs (2^k)) ≠ PC.word xs n
  have hp2 {j : ℕ} (hj : j < rs.length) : 2^j < 2^rs.length := Nat.pow_lt_pow_right one_lt_two hj
  have base (n : ℕ) (hn : n ∈ l.reps) : Bad n := by
    intro α hfix hw
    obtain ⟨hn1,h4⟩ := h6 n hn
    have hn1 := Nat.blt_eq.mp hn1
    have hv : ∀ i, (hi : i < (pre k n).length) → α (PC.word xs (2^i)) = PC.word xs (pre k n)[i] := fun i hi => by
      have hi' : i < k+1 := by simpa [pre] using hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h5 | rfl
      · rw [hfix i h5]; simp [pre,List.getElem_append_left,h5]
      · rw [hw]; simp [pre]
    have a1 := dead_sound hm hp hSt α vs hvs l.tss (pre k n) (by simpa [pre] using hkn) hv
    have a2 := killD_sound hm hp hSt α vs hvs (d+1) (pre k n) fun i hi => by rw [hv i hi,inv_mul_cancel]; exact one_mem _
    rw [a1,a2] at h4; cases h4
  have spread : ∀ (st : List (ℕ × ℕ)) (B : ℕ), (∀ n, B.testBit n = true → Bad n) →
      ∀ n, (grow m S l.us st B).testBit n = true → Bad n := by
    intro st
    induction st with
    | nil => exact fun B hB => hB
    | cons t st ih =>
      obtain ⟨n',i⟩ := t
      intro B hB
      rw [grow]
      refine ih _ fun n hn => ?_
      cases hc : (B.testBit n' && l.us.any (Nat.beq i)) with
      | false => rw [hc] at hn; exact hB n hn
      | true =>
        rw [hc,cond_true,Nat.testBit_or,Bool.or_eq_true] at hn
        rcases hn with hn | hn
        · exact hB n hn
        rw [Nat.testBit_two_pow] at hn
        have hn := of_decide_eq_true hn
        rw [Bool.and_eq_true,List.any_eq_true] at hc
        obtain ⟨hc1,j,hj,hc2⟩ := hc
        obtain rfl := Nat.eq_of_beq_eq_true hc2
        obtain ⟨h7,h8⟩ := h5 _ hj
        have h7 := Nat.blt_eq.mp h7
        obtain ⟨β,-,hβ⟩ := hS S[i] (List.getElem_mem h7)
        have hg : S.getD i [] = S[i] := by simp [List.getD_eq_getElem?_getD,h7]
        rw [hg] at h8 hn
        intro α hα hw
        refine hB n' hc1 (β⁻¹*α) (fun j hj => ?_) ?_
        · change β.symm (α _) = _
          rw [MulEquiv.symm_apply_eq,hα j hj,val hβ j (hj.trans hkn),h8 j hj]
        · change β.symm (α _) = _
          rw [MulEquiv.symm_apply_eq,hw,← hn,img_word hm (map_mul β) hβ]
  obtain ⟨n',hn'⟩ := hp.exists_word_eq (α (PC.word xs (2^k)))
  obtain ⟨n,hn,hw⟩ : ∃ n < 2^rs.length, PC.word xs n = α (PC.word xs (2^k)) :=
    ⟨n' % 2^rs.length,Nat.mod_lt _ (Nat.two_pow_pos _),by rw [Relations.word_mod_code hp.rels,hn']⟩
  have h4 := congrArg (fun z => z.testBit n) h3
  simp only [Nat.testBit_mod_two_pow,hn,decide_true,Bool.true_and,Nat.testBit_two_pow_sub_one,Nat.testBit_or,Bool.or_eq_true] at h4
  rcases h4 with h4 | h4
  · obtain ⟨r,hr,h4⟩ := mask_mem k n _ h4
    obtain ⟨w,hwm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨β,hβ,he⟩ := im_mem hm hp S H hS w (fun i hi => by simpa using h1 w hwm i hi)
    refine ⟨β,hβ,fun j hj => ?_⟩
    change β.symm (α _) = _
    rw [MulEquiv.symm_apply_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [hfix j hj,val he j (hj.trans hkn),h2 _ hr j hj]
    · rw [val he j hkn,h4,hw]
  · exact absurd hw.symm (spread _ _ (fun n hn => base n (mask_mem' n _ hn)) n h4 α hfix)

def levelsOk (r d : ℕ) (m : ℕ → ℕ → ℕ) (vs : List VT) (S : List (List ℕ)) : ℕ → List Lev → Bool
  | _,[] => true
  | k,l::ls => levelOk r d m vs S k l && levelsOk r d m vs S (k+1) ls

theorem complete [Finite Q] {m : ℕ → ℕ → ℕ} (hm : Rule rs xs m) (hp : PC.Presents rs xs) {d₀ e₀ : ℕ} (hSt : Strata xs d₀ e₀) (vs : List VT)
    (hvs : (vs.all fun t => t.all (fitV d₀ e₀)) = true) (S : List (List ℕ)) (H : Subgroup (Q ≃* Q)) (hS : ∀ s ∈ S, ∃ α ∈ H, xs.map α = s.map (PC.word xs)) (defs : List (List ℕ)) (d : ℕ) (hd : d ≤ rs.length)
    (hdefs : defs.map (wc m ((List.range d).map (2^·))) = (List.range rs.length).map (2^·)) :
    ∀ (ls : List Lev) (k : ℕ), k + ls.length = d →
      levelsOk rs.length d₀ m vs S k ls = true → ∀ α : Q ≃* Q, (∀ j < k, α (PC.word xs (2^j)) = PC.word xs (2^j)) → α ∈ H
  | [],k,hkd,_,α,hfix => by
    have hkd' : k = d := hkd
    subst hkd'
    have hl := Relations.length hp.rels
    have : α = 1 := by
      apply MulEquiv.toMonoidHom_injective
      apply hp.hom_ext_getElem
      intro j hj
      have h1 : j < rs.length := hl ▸ hj
      have h2 := congrArg (fun l => l[j]?) hdefs
      have h3 : j < defs.length := by
        have := congrArg List.length hdefs
        simp only [List.length_map,List.length_range] at this
        omega
      simp only [List.getElem?_map,List.getElem?_eq_getElem h3,List.getElem?_range h1,
        Option.map_some,Option.some.injEq] at h2
      change α xs[j] = xs[j]
      rw [← PC.word_single xs j hj,← h2,(wc_word hm _ _).2,map_list_prod,List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      by_cases hi : i < k
      · simp [List.getD_eq_getElem?_getD,hi,hfix i hi]
      · simp [List.getD_eq_getElem?_getD,hi,PC.word_zero]
    rw [this]; exact H.one_mem
  | l::ls,k,hkd,hc,α,hfix => by
    rw [levelsOk,Bool.and_eq_true] at hc
    rw [List.length_cons] at hkd
    obtain ⟨β,hβ,h1⟩ := level_step hm hp hSt vs hvs S H hS k (by omega) l hc.1 α hfix
    have h2 := complete hm hp hSt vs hvs S H hS defs d hd hdefs ls (k+1) (by omega) hc.2 (β⁻¹*α) h1
    have := H.mul_mem hβ h2
    rwa [mul_inv_cancel_left] at this

/-- Daten der vollen Automorphismengruppe. -/
structure Auts (rs : Code) (d₀ e₀ : ℕ) (m : ℕ → ℕ → ℕ) (vs : List VT) (chain : List (List ℕ × List ℕ × ℕ × List (List ℕ))) (extra : List (List ℕ)) (defs : List (List ℕ))
    (ls : List Lev) : Prop where
  fit : (vs.all fun t => t.all (fitV d₀ e₀)) = true
  link : chainOk rs m chain = true
  short : (extra.all fun w => w.all (Nat.blt · chain.length)) = true
  d : ls.length ≤ rs.length
  defs : defs.map (wc m ((List.range ls.length).map (2^·))) = (List.range rs.length).map (2^·)
  levels : levelsOk rs.length d₀ m vs (chain.map Prod.fst ++ extra.map (im m rs.length (chain.map Prod.fst))) 0 ls = true

/-- Die volle Automorphismengruppe als Kette. -/
theorem Auts.all [Finite Q] {d₀ e₀ : ℕ} (hSt : Strata xs d₀ e₀) {chain : List (List ℕ × List ℕ × ℕ × List (List ℕ))} {extra defs : List (List ℕ)}
    {ls : List Lev} {m : ℕ → ℕ → ℕ} {vs : List VT} (h : Auts rs d₀ e₀ m vs chain extra defs ls) (hm : Rule rs xs m) (hp : PC.Presents rs xs) :
    ∃ gs : List ((Q ≃* Q) × ℕ), List.Forall₂ (fun (t : List ℕ × ℕ) g => Im xs t.1 g.1 ∧ t.2 = g.2) (chain.map fun t => (t.1,t.2.2.1)) gs ∧
      Prim gs ∧ cl (gs.map Prod.fst) = ⊤ := by
  obtain ⟨gs,h1,h2⟩ := chain_prim hp hm chain h.link
  refine ⟨gs,by rw [List.forall₂_map_left_iff]; exact h1,h2,(Subgroup.eq_top_iff' _).mpr fun α => ?_⟩
  set H := cl (gs.map Prod.fst)
  have hbase : ∀ s ∈ chain.map Prod.fst, ∃ α ∈ H, xs.map α = s.map (PC.word xs) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hs
    have hi1 : i < chain.length := by simpa using hi
    have hi2 : i < gs.length := h1.length_eq ▸ hi1
    have h3 := List.Forall₂.get h1 hi1 hi2
    refine ⟨gs[i].1⁻¹,H.inv_mem (Subgroup.subset_closure (List.mem_map_of_mem (List.getElem_mem _))),?_⟩
    simp only [List.getElem_map]; exact h3.1
  refine complete hm hp hSt vs h.fit _ H (fun s hs => ?_) defs ls.length h.d h.defs ls 0 (Nat.zero_add _) h.levels α fun j hj => absurd hj (Nat.not_lt_zero j)
  rcases List.mem_append.mp hs with hs | hs
  · exact hbase s hs
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    refine im_mem hm hp _ H hbase w fun i hi => ?_
    have := List.all_eq_true.mp (List.all_eq_true.mp h.short w hw) i hi
    simpa using this

end Gruppen2048.Fifth.Full
