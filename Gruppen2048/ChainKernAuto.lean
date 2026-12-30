module

public import Gruppen2048.ChainKernSite
public import Gruppen2048.ChainKernTable

/-! # Alle Automorphismen, die A erhalten, werden von einer geprüften Liste erzeugt (d = 5, e = 3)

Stufe V: Wirkung auf Q/Φ, dann Stufe K: Verschiebungen um Φ. In jeder Stufe wird jede mögliche Lage durch Anwenden
der Liste auf die Ruhelage zurückgeführt. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC Gruppen2048.PC.Mark
open Gruppen2048.Flat.Mask (slot)
open Gruppen2048.Flat.S (X D Bits valQ form field mon Pos)

open scoped commutatorElement

/-! ### Zahlen aus Bits -/

def num : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, b => Nat.bit (b 0) (num n fun i => b (i+1))

theorem num_bit (n : ℕ) (b : ℕ → Bool) (k : ℕ) : (num n b).testBit k = (decide (k < n) && b k) := by
  induction n generalizing b k with
  | zero => simp [num]
  | succ n ih =>
    cases k with
    | zero => rw [num,Nat.testBit_bit_zero]; simp
    | succ k => rw [num,Nat.testBit_bit_succ,ih]; simp

theorem num_lt (n : ℕ) (b : ℕ → Bool) : num n b < 2^n :=
  Nat.lt_pow_two_of_testBit _ fun k hk => by rw [num_bit]; simp [not_lt.mpr hk]

theorem num_xor (n : ℕ) (b c : ℕ → Bool) : num n (fun i => b i ^^ c i) = num n b ^^^ num n c := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_xor,num_bit,num_bit,num_bit]; cases decide (k < n) <;> simp

theorem nhom_word {G : Type} [Group G] (K : Subgroup G) (h : G → ℕ) (hm : ∀ p ∈ K, ∀ q ∈ K, h (p*q) = h p ^^^ h q) (l : List G)
    (hl : ∀ g ∈ l, g ∈ K) (n : ℕ) : PC.word l n ∈ K ∧ h (PC.word l n) = applyBits (l.map h) n := by
  have h1 : h 1 = 0 := by
    have := hm 1 K.one_mem 1 K.one_mem
    rw [one_mul] at this
    exact this.trans (Nat.xor_self _)
  induction l generalizing n with
  | nil => exact ⟨K.one_mem,h1⟩
  | cons g l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨i1,i2⟩ := ih hl.2 (n >>> 1)
    rw [PC.word,List.map_cons,applyBits]
    split
    · exact ⟨K.mul_mem i1 hl.1,by rw [hm _ i1 _ hl.1,i2,Nat.xor_comm]⟩
    · exact ⟨i1,by rw [Nat.zero_xor,i2]⟩

/-! ### Wertetabellen quadratischer Formen -/

def vec (n : ℕ) : X := fun i => field (n.testBit i)

def monTab : List ℕ := (List.finRange 15).map fun k => num 32 fun n => mon (vec n) k

theorem field_xor (a b : Bool) : field (a ^^ b) = field a + field b := by cases a <;> cases b <;> decide

theorem apply_sum (cs : List ℕ) (c n : ℕ) :
    field ((applyBits cs c).testBit n) = ∑ i : Fin cs.length, field (c.testBit i) * field ((cs.getD i.val 0).testBit n) := by
  induction cs generalizing c with
  | nil => simp [applyBits,field]
  | cons a cs ih =>
    rw [applyBits,Nat.testBit_xor,field_xor,ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := cs.length) _).symm
    congr 1
    · cases h : c.testBit 0 <;> simp [h,field]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_shiftRight,Nat.add_comm]; rfl

theorem monTab_bit (k : Fin 15) (n : ℕ) (hn : n < 32) : (monTab.getD k.val 0).testBit n = mon (vec n) k := by
  have : ∀ k : Fin 15, ∀ n < 32, (monTab.getD k.val 0).testBit n = mon (vec n) k := by decide +kernel
  exact this k n hn

def tabV (c : ℕ) : ℕ := applyBits monTab c

theorem tabV_bit (c : Bits) (n : ℕ) (hn : n < 32) : (tabV c).testBit n = valQ (form c) (vec n) := by
  have h : field ((tabV c).testBit n) = Flat.S.dot c (mon (vec n)) := by
    rw [tabV,apply_sum]
    have hl : monTab.length = 15 := by simp [monTab]
    unfold Flat.S.dot
    refine Fintype.sum_equiv (finCongr hl) _ _ fun i => ?_
    unfold Flat.S.weight
    exact congrArg (fun t => _ * field t) (monTab_bit (finCongr hl i) n hn)
  rw [Flat.S.val_dot,← h,Flat.S.to_bool]

/-- Wertetabellen von C, CA, CB. -/
def tabC (y : Typ) : ℕ := num 32 fun n => S.bool (cform y (vec n))
def tabCA (y : Typ) : ℕ := num 32 fun n => S.bool (cform y (vec n) * vec n 0)
def tabCB (y : Typ) : ℕ := num 32 fun n => S.bool (cform y (vec n) * vec n 1)

/-! ### Die Prüfungen -/

def gcols (g : Gen) : List ℕ := (g.img.take 5).map (· % 32)
def gshift (g : Gen) : List ℕ := (g.img.take 5).map (· >>> 5)

def one5 : List ℕ := [1,2,4,8,16]

def runV (gens : List Gen) (cs : List ℕ) (is : List ℕ) : List ℕ :=
  is.foldl (fun cs i => match gens[i]? with | some g => cs.map (applyBits (gcols g)) | none => cs) cs

def fitV (V U C : ℕ) (ε : Bool) (m n : ℕ) : Bool :=
  V.testBit n == U.testBit m && n.testBit 0 == m.testBit 0 && n.testBit 1 == (m.testBit 1 ^^ (ε && m.testBit 0)) &&
    C.testBit n == C.testBit m && n != 0

def goV (T : ℕ → ℕ → Bool) (fin : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, sp => fin sp
  | k+1, sp => (List.range 32).all fun n =>
      !((List.range sp.length).all fun i => T (sp.length + i) (n ^^^ sp.getD i 0)) || goV T fin k (sp ++ sp.map (n ^^^ ·))

/-- Stufe j: Sind die ersten j Spalten in Ruhelage, so führt das Tafelwort auch die nächste zurück, oder es gibt keine Fortsetzung. -/
def levelV (T : ℕ → ℕ → Bool) (gens : List Gen) (tb : List (List ℕ)) (j n : ℕ) : Bool :=
  !((List.range (2^j)).all fun i => i == 0 || T i i) || !((List.range (2^j)).all fun i => T (2^j+i) (n ^^^ i)) ||
    runV gens ((List.range j).map (2^·) ++ [n]) (tb.getD n []) == (List.range (j+1)).map (2^·) ||
    goV T (fun _ => false) (4-j) (List.range (2^j) ++ (List.range (2^j)).map (n ^^^ ·))

def checkV (y : Typ) (c : ℕ) (gens : List Gen) (lv : List (ℕ × List (List ℕ))) : Bool :=
  let V := tabV c
  let C := tabC y
  let CA := tabCA y
  let CB := tabCB y
  [false,true].all fun ε => [false,true].all fun u => [false,true].all fun v =>
    let U := V ^^^ ((if u then CA else 0) ^^^ (if v then CB else 0))
    (List.range 5).all fun j => (List.range 32).all fun n => levelV (fitV V U C ε) gens (lv.getD j (0,[])).2 j n

def elim (vs : List ℕ) (v : ℕ) : ℕ := vs.foldl (fun v t => if v.testBit t.log2 then v ^^^ t else v) v

/-- Bits 2j, 2j+1: Anteile der Verschiebung von x_j. -/
def packK (ps : List ℕ) : ℕ := num 10 fun i => (ps.getD (i/2) 0).testBit (i%2)

def gensK (gens : List Gen) : List ℕ :=
  (gens.filter fun g => gcols g == one5).map fun g => packK (gshift g)

def gensR (gens : List Gen) : List ℕ :=
  (gens.filter fun g => gcols g == one5 && g.img.getD 7 0 == 128 && packK (gshift g) == 0).map fun g => packK ((gshift g).map (· >>> 2))

/-- Tabellen von X_j·B (gerade Stelle) und X_j·A (ungerade Stelle). -/
def tabK : List ℕ := (List.range 10).map fun i => num 32 fun n => n.testBit (i/2) && n.testBit (if i % 2 = 0 then 1 else 0)

def checkK (y : Typ) (c : ℕ) (gens : List Gen) : Bool :=
  let l := (List.range 8).map (applyBits [tabCA y,tabCB y,tabV c])
  let vs := gensK gens
  let ws := gensR gens
  (List.range 1024).all (fun v => !l.contains (applyBits tabK v) || elim vs v == 0) &&
    (List.range 1024).all fun v => elim ws v == 0

def autoOK (y : Typ) (c : ℕ) (gens : List Gen) (lv : List (ℕ × List (List ℕ))) : Bool :=
  gens.all (fun g => (g.img.drop 5).all (· % 32 == 0)) && checkV y c gens lv && checkK y c gens

/-! ### Rückzug der Struktur entlang eines Automorphismus -/

namespace Std

variable {Q : Type} [Group Q] {A : Q → F} (s : Std Q A)

theorem mem_iff {Q Q' : Type} [Group Q] [Group Q'] (σ : Q ≃* Q') (i : ℕ) (q : Q) : σ q ∈ series Q' i ↔ q ∈ series Q i := by
  constructor
  · intro h
    have h1 := Subgroup.mem_map_of_mem σ.symm.toMonoidHom h
    rw [series_map σ.symm.toMonoidHom σ.symm.surjective] at h1
    have : σ.symm (σ q) ∈ series Q i := h1
    rwa [σ.symm_apply_apply] at this
  · intro h
    have h1 := Subgroup.mem_map_of_mem σ.toMonoidHom h
    rwa [series_map σ.toMonoidHom σ.surjective] at h1

def comap {Q' : Type} [Group Q'] {A' : Q' → F} (s : Std Q' A') (σ : Q ≃* Q') (h : ∀ q, A' (σ q) = A q) : Std Q A where
  t := σ.symm s.t
  z := σ.symm s.z
  B q := s.B (σ q)
  C q := s.C (σ q)
  a q := s.a (σ q)
  b q := s.b (σ q)
  k q := s.k (σ q)
  t_mem := by rw [← mem_iff σ,σ.apply_symm_apply]; exact s.t_mem
  t_all x hx := by
    rcases s.t_all _ ((mem_iff σ 2 x).mpr hx) with h | h
    · exact .inl (σ.map_eq_one_iff.mp h)
    · exact .inr (by rw [← h,σ.symm_apply_apply])
  t_comm x := σ.injective (by rw [map_mul,map_mul,σ.apply_symm_apply]; exact s.t_comm _)
  A_mul x y := by rw [← h,← h,← h,map_mul,s.A_mul]
  B_mul x y := by rw [map_mul,s.B_mul]
  C_mul x y := by rw [map_mul,s.C_mul]
  a_mul x hx y hy := by rw [map_mul,s.a_mul _ ((mem_iff σ 1 x).mpr hx) _ ((mem_iff σ 1 y).mpr hy)]
  b_mul x hx y hy := by rw [map_mul,s.b_mul _ ((mem_iff σ 1 x).mpr hx) _ ((mem_iff σ 1 y).mpr hy)]
  k_mul x hx y hy := by rw [map_mul,s.k_mul _ ((mem_iff σ 1 x).mpr hx) _ ((mem_iff σ 1 y).mpr hy)]
  A_z := by rw [← h,σ.apply_symm_apply]; exact s.A_z
  B_z := by rw [σ.apply_symm_apply]; exact s.B_z
  C_z := by rw [σ.apply_symm_apply]; exact s.C_z
  a_t := by rw [σ.apply_symm_apply]; exact s.a_t
  b_t := by rw [σ.apply_symm_apply]; exact s.b_t
  k_t := by rw [σ.apply_symm_apply]; exact s.k_t
  a_sq x := by rw [map_pow,s.a_sq,h]
  b_sq x := by rw [map_pow,s.b_sq]
  k_sq x h1 h2 := by rw [map_pow]; exact s.k_sq _ ((h x).trans h1) h2
  sq_one w hw := σ.injective (by rw [map_pow,map_one]; exact s.sq_one _ ((mem_iff σ 1 w).mpr hw))
  comm w hw x hx := σ.injective (by rw [map_mul,map_mul]; exact s.comm _ ((mem_iff σ 1 w).mpr hw) _ ((mem_iff σ 1 x).mpr hx))
  act w hw x := σ.injective (by
    rw [map_commutatorElement,s.act _ ((mem_iff σ 1 w).mpr hw),h]
    split
    · rw [map_one]
    · rw [σ.apply_symm_apply])
  B_out := by
    obtain ⟨x,h1,h2⟩ := s.B_out
    exact ⟨σ.symm x,by rw [← h,σ.apply_symm_apply]; exact h1,by rw [σ.apply_symm_apply]; exact h2⟩

/-- Wirkung eines Automorphismus auf alle Koordinaten. -/
theorem transport (c : Coords s 5 3) (σ : Q ≃* Q) (h : ∀ q, A (σ q) = A q) : ∃ ε u v l0 l1 l2 : F,
    (∀ q, s.B (σ q) = s.B q + ε * A q) ∧ (∀ q, s.C (σ q) = s.C q) ∧
    (∀ w ∈ series Q 1, s.a (σ w) = s.a w) ∧ (∀ w ∈ series Q 1, s.b (σ w) = s.b w + ε * s.a w) ∧
    (∀ w ∈ series Q 1, c.W 2 (σ w) = u * s.a w + v * s.b w + c.W 2 w) ∧
    (∀ w ∈ series Q 1, s.k (σ w) = s.k w + (l0 * s.a w + l1 * s.b w + l2 * c.W 2 w)) := by
  let s' := s.comap σ h
  have ht : σ s.t = s.t := by
    have : σ.symm s.t = s.t := t_eq s s'
    rw [← this,σ.apply_symm_apply]; exact this.symm
  have hm (w) (hw : w ∈ series Q 1) : σ w ∈ series Q 1 := (mem_iff σ 1 w).mpr hw
  obtain ⟨u,v,w,hW⟩ := c.expand (g := fun q => c.W 2 (σ q)) (fun p hp q hq => by
    rw [map_mul,c.W_mul 2 _ (hm p hp) _ (hm q hq)]) (by rw [ht]; exact c.W_t 2 (by decide))
  obtain ⟨l0,l1,l2,hk⟩ := c.expand (g := fun q => s.k (σ q) + s.k q) (fun p hp q hq => by
    rw [map_mul,s.k_mul _ (hm p hp) _ (hm q hq),s.k_mul p hp q hq]; ring) (by rw [ht]; exact dbl _)
  have w1 : w = 1 := by
    refine (scalar_cases w).resolve_left fun h0 => ?_
    obtain ⟨q,hq,_,h1⟩ := c.W_sur fun m => if m = 2 then 1 else 0
    obtain ⟨p,rfl⟩ := σ.surjective q
    have hp := (mem_iff σ 1 p).mp hq
    have h2 := hW p hp
    have a0 : s.a p = 0 := by
      have : s.a (σ p) = s.a p := a_eq s s' hp
      rw [← this,← c.W0 _ hq,h1 0 (by decide)]; rfl
    have b0 : s.b p = 0 := by
      have : s.b (σ p) = s.b p + _ * s.a p := b_eq s s' hp
      rw [← c.W1 _ hq,h1 1 (by decide),a0,mul_zero,add_zero] at this; exact this.symm
    rw [h1 2 (by decide),h0,c.W0 p hp,c.W1 p hp,a0,b0] at h2
    simp at h2
  refine ⟨s'.B s.z,u,v,l0,l1,l2,B_eq s s',C_eq s s',fun w hw => a_eq s s' hw,fun w hw => b_eq s s' hw,fun w hw => ?_,fun w hw => ?_⟩
  · rw [← c.W0 w hw,← c.W1 w hw]; have := hW w hw; rw [w1,one_mul] at this; exact this
  · have := hk w hw
    rw [← c.W0 w hw,← c.W1 w hw,← this]; linear_combination (-s.k w) * (by decide : (2:F) = 0)

end Std

end Gruppen2048.Chain.Two
