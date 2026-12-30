module

public import Gruppen2048.ChainKernFull
public import Gruppen2048.ChainDuoTable

/-! # Alle Automorphismen, die A erhalten, werden von einer geprüften Liste erzeugt (d = 4, e = 4): Prüfungen

Stufe V: Wirkung auf Q/Φ, Stufe K: Verschiebungen um Φ modulo ⟨w₂,w₃,t⟩, Stufe R: der Rest. -/

@[expose] public section

namespace Gruppen2048.Chain.Two.Duo

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat Gruppen2048.PC Gruppen2048.PC.Mark
open Gruppen2048.Flat.Mask (slot Word)
open Gruppen2048.Flat.L (X D valQ form field mon Pos bool)

open scoped commutatorElement

/-! ### Wertetabellen -/

def vec (n : ℕ) : X := fun i => field (n.testBit i)

def monTab : List ℕ := (List.finRange 10).map fun k => num 16 fun n => mon (vec n) k

theorem apply_sum (cs : List ℕ) (c n : ℕ) :
    field ((applyBits cs c).testBit n) = ∑ i : Fin cs.length, field (c.testBit i) * field ((cs.getD i.val 0).testBit n) := by
  induction cs generalizing c with
  | nil => simp [applyBits,field]
  | cons a cs ih =>
    rw [applyBits,Nat.testBit_xor,L.field_add,ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := cs.length) _).symm
    congr 1
    · cases h : c.testBit 0 <;> simp [h,field]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_shiftRight,Nat.add_comm]; rfl

theorem monTab_bit (k : Fin 10) (n : ℕ) (hn : n < 16) : (monTab.getD k.val 0).testBit n = mon (vec n) k := by
  have : ∀ k : Fin 10, ∀ n < 16, (monTab.getD k.val 0).testBit n = mon (vec n) k := by decide +kernel
  exact this k n hn

def tabV (c : ℕ) : ℕ := applyBits monTab c

theorem tabV_bit (c : L.Bits) (n : ℕ) (hn : n < 16) : (tabV c).testBit n = valQ (form c) (vec n) := by
  have h : field ((tabV c).testBit n) = Flat.L.dot c (mon (vec n)) := by
    rw [tabV,apply_sum]
    have hl : monTab.length = 10 := by simp [monTab]
    unfold Flat.L.dot
    refine Fintype.sum_equiv (finCongr hl) _ _ fun i => ?_
    unfold Flat.L.weight
    exact congrArg (fun t => _ * field t) (monTab_bit (finCongr hl i) n hn)
  rw [Flat.L.val_dot,← h,Flat.L.to_bool]

/-- Wertetabellen von V₁, V₂, C, CA, CB. -/
def tabV1 (c : ℕ) : ℕ := tabV (c % 2^10)
def tabV2 (c : ℕ) : ℕ := tabV (c / 2^10)
def tabC (y : Typ) : ℕ := num 16 fun n => bool (cform y (vec n))
def tabCA (y : Typ) : ℕ := num 16 fun n => bool (cform y (vec n) * vec n 0)
def tabCB (y : Typ) : ℕ := num 16 fun n => bool (cform y (vec n) * vec n 1)

theorem tabV1_bit (c : Bits) (n : ℕ) (hn : n < 16) : (tabV1 c).testBit n = v1 c (vec n) := tabV_bit (lo c) n hn
theorem tabV2_bit (c : Bits) (n : ℕ) (hn : n < 16) : (tabV2 c).testBit n = v2 c (vec n) := tabV_bit (Duo.hi c) n hn

/-- Tafel der Kombination r der vier Formen. -/
def tabR (y : Typ) (c r : ℕ) : ℕ := applyBits [tabV1 c,tabV2 c,tabCA y,tabCB y] r

theorem tabR_bit (y : Typ) (c : Bits) (r n : ℕ) (hr : r < 16) (hn : n < 16) : (tabR y c r).testBit n = comb y c (vec n) r := by
  have h : (applyBits [tabV1 c,tabV2 c,tabCA y,tabCB y] r).testBit n = ((r.testBit 0 && (tabV1 c).testBit n) ^^ (r.testBit 1 && (tabV2 c).testBit n) ^^
      (r.testBit 2 && (tabCA y).testBit n) ^^ (r.testBit 3 && (tabCB y).testBit n)) := by
    simp only [applyBits,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_zero,Nat.zero_testBit,Bool.xor_false]
    rw [show 1+1 = 2 from rfl,show 1+2 = 3 from rfl]
    have it (b : Bool) (T : ℕ) : (if b = true then T else 0).testBit n = (b && T.testBit n) := by cases b <;> simp
    rw [it,it,it,it]; simp only [Bool.xor_assoc]
  rw [tabR,h,tabV1_bit c n hn,tabV2_bit c n hn,tabCA,tabCB,num_bit,num_bit,decide_eq_true hn,Bool.true_and,Bool.true_and]
  rfl

/-! ### Die Prüfungen -/

def gcols (g : Gen) : List ℕ := (g.img.take 4).map (· % 16)
def gshift (g : Gen) : List ℕ := (g.img.take 4).map (· >>> 4)

def one4 : List ℕ := [1,2,4,8]

def runV (gens : List Gen) (cs : List ℕ) (is : List ℕ) : List ℕ :=
  is.foldl (fun cs i => match gens[i]? with | some g => cs.map (applyBits (gcols g)) | none => cs) cs

def fitV (V1 U1 V2 U2 C : ℕ) (ε : Bool) (m n : ℕ) : Bool :=
  V1.testBit n == U1.testBit m && V2.testBit n == U2.testBit m && n.testBit 0 == m.testBit 0 && n.testBit 1 == (m.testBit 1 ^^ (ε && m.testBit 0)) &&
    C.testBit n == C.testBit m && n != 0

def goV (T : ℕ → ℕ → Bool) (fin : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, sp => fin sp
  | k+1, sp => (List.range 16).all fun n =>
      !((List.range sp.length).all fun i => T (sp.length + i) (n ^^^ sp.getD i 0)) || goV T fin k (sp ++ sp.map (n ^^^ ·))

/-- Stufe j: Liegen die ersten j Spalten in Ruhelage (und ist das zulässig), so führt das Tafelwort auch die nächste zurück,
oder es gibt keine Fortsetzung. -/
def levelV (T : ℕ → ℕ → Bool) (gens : List Gen) (tb : List (List ℕ)) (j : ℕ) : Bool :=
  !((List.range (2^j)).all fun i => i == 0 || T i i) || (List.range 16).all fun n =>
    !((List.range (2^j)).all fun i => T (2^j+i) (n ^^^ i)) ||
    runV gens ((List.range j).map (2^·) ++ [n]) (tb.getD n []) == (List.range (j+1)).map (2^·) ||
    goV T (fun _ => false) (3-j) (List.range (2^j) ++ (List.range (2^j)).map (n ^^^ ·))

/-- Paare unabhängiger Kombinationen. -/
def pairsR : List (ℕ × ℕ) := (List.range 16).flatMap fun r => ((List.range 16).filter fun t => r%4 != 0 && t%4 != 0 && r%4 != t%4).map fun t => (r,t)

theorem mem_pairsR {r t : ℕ} (hr : r < 16) (ht : t < 16) (h1 : r%4 ≠ 0) (h2 : t%4 ≠ 0) (h3 : r%4 ≠ t%4) : (r,t) ∈ pairsR := by
  refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_range.mpr ht,?_⟩,rfl⟩⟩
  simp [h1,h2,h3]

def checkV (y : Typ) (c : ℕ) (gens : List Gen) (lv : List (ℕ × List (List ℕ))) : Bool :=
  let V1 := tabV1 c
  let V2 := tabV2 c
  let C := tabC y
  let Us := (List.range 16).map (tabR y c)
  [false,true].all fun ε => pairsR.all fun p =>
    (List.range 4).all fun j => levelV (fitV V1 (Us.getD p.1 0) V2 (Us.getD p.2 0) C ε) gens (lv.getD j (0,[])).2 j

/-- Je b Bits aus vier Zahlen. -/
def pack (b : ℕ) (ps : List ℕ) : ℕ := num (4*b) fun i => (ps.getD (i/b) 0).testBit (i%b)

def gensK (gens : List Gen) : List ℕ :=
  (gens.filter fun g => gcols g == one4).map fun g => pack 2 (gshift g)

def gensR (gens : List Gen) : List ℕ :=
  (gens.filter fun g => gcols g == one4 && g.img.getD 6 0 == 64 && g.img.getD 7 0 == 128 && pack 2 (gshift g) == 0).map fun g => pack 3 ((gshift g).map (· >>> 2))

/-- Tabellen von X_j·B (gerade Stelle) und X_j·A (ungerade Stelle). -/
def tabK : List ℕ := (List.range 8).map fun i => num 16 fun n => n.testBit (i/2) && n.testBit (if i % 2 = 0 then 1 else 0)

/-- Die Grunderzeuger der Stufe R in fester Reihenfolge. -/
def unitsR : List ℕ := (List.range 12).map fun i => 2^(11-i)

def checkK (y : Typ) (c : ℕ) (gens : List Gen) : Bool :=
  let l := (List.range 16).map (tabR y c)
  let vs := gensK gens
  (List.range 256).all (fun v => !l.contains (applyBits tabK v) || elim vs v == 0) && gensR gens == unitsR

theorem unitsR_all (v : ℕ) (hv : v < 4096) : elim unitsR v = 0 := by
  have : ∀ a < 64, ∀ b < 64, elim unitsR (64*a+b) = 0 := by decide +kernel
  rw [← Nat.div_add_mod v 64]; exact this _ (by omega) _ (by omega)

def autoOK (y : Typ) (c : ℕ) (gens : List Gen) (lv : List (ℕ × List (List ℕ))) : Bool := checkV y c gens lv && checkK y c gens

/-! ### Vergleich zweier Karten derselben Gruppe -/

theorem Chart.change {Q : Type} [Group Q] {A : Q → F} {s s' : Std Q A} {y y' : Typ} {c c' : Bits} (k : Chart s y c) (k' : Chart s' y' c') :
    ∃ r < 16, ∃ t < 16, r%4 ≠ 0 ∧ t%4 ≠ 0 ∧ r%4 ≠ t%4 ∧
      ∀ q, bool (k'.W 2 (q^2)) = comb y c (fun i => k.X i q) r ∧ bool (k'.W 3 (q^2)) = comb y c (fun i => k.X i q) t := by
  obtain ⟨u0,u1,u2,u3,hU⟩ := expand k.toCoords (k'.W_mul 2) (by rw [← Std.t_eq s s']; exact k'.W_t 2 (by decide))
  obtain ⟨v0,v1',v2',v3,hV⟩ := expand k.toCoords (k'.W_mul 3) (by rw [← Std.t_eq s s']; exact k'.W_t 3 (by decide))
  have on (g : ℕ → F) (h0 : g 0 = 0) (h1 : g 1 = 0) : ∃ q ∈ series Q 1, k'.W 2 q = g 2 ∧ k'.W 3 q = g 3 ∧ k.W 0 q = 0 ∧ k.W 1 q = 0 := by
    obtain ⟨q,hq,_,h⟩ := k'.W_sur g
    have a0 : s.a q = 0 := by rw [← Std.a_eq s s' hq,← k'.W0 q hq,h 0 (by decide),h0]
    have b0 : s.b q = 0 := by
      have := Std.b_eq s s' hq
      rw [← k'.W1 q hq,h 1 (by decide),h1,a0,mul_zero,add_zero] at this; exact this.symm
    exact ⟨q,hq,h 2 (by decide),h 3 (by decide),by rw [k.W0 q hq,a0],by rw [k.W1 q hq,b0]⟩
  have eqn (g : ℕ → F) (h0 : g 0 = 0) (h1 : g 1 = 0) : ∃ a b : F, g 2 = u2*a+u3*b ∧ g 3 = v2'*a+v3*b := by
    obtain ⟨q,hq,e2,e3,z0,z1⟩ := on g h0 h1
    have h2 := hU q hq; have h3 := hV q hq
    rw [e2,z0,z1] at h2; rw [e3,z0,z1] at h3
    exact ⟨k.W 2 q,k.W 3 q,by rw [h2]; ring,by rw [h3]; ring⟩
  have mods : (bool u2).toNat + 2*(bool u3).toNat ≠ 0 ∧ (bool v2').toNat + 2*(bool v3).toNat ≠ 0 ∧
      (bool u2).toNat + 2*(bool u3).toNat ≠ (bool v2').toNat + 2*(bool v3).toNat := by
    obtain ⟨a,b,h1,h2⟩ := eqn (fun m => if m = 2 then 1 else 0) rfl rfl
    obtain ⟨a',b',h3,h4⟩ := eqn (fun m => if m = 3 then 1 else 0) rfl rfl
    have e1 : (1:F) = u2*a+u3*b := h1
    have e2 : (0:F) = v2'*a+v3*b := h2
    have e3 : (0:F) = u2*a'+u3*b' := h3
    have e4 : (1:F) = v2'*a'+v3*b' := h4
    clear h1 h2 h3 h4 on eqn hU hV
    revert u2 u3 v2' v3 a b a' b'; decide +kernel
  refine ⟨_,code4_lt u0 u1 u2 u3,_,code4_lt v0 v1' v2' v3,by rw [code4_mod]; exact mods.1,by rw [code4_mod]; exact mods.2.1,
    by rw [code4_mod,code4_mod]; exact mods.2.2,fun q => ⟨?_,?_⟩⟩
  · rw [k.comb_eval,hU _ (p1 q)]
  · rw [k.comb_eval,hV _ (p1 q)]

/-- Rückzug einer Karte. -/
def Chart.comap {Q Q' : Type} [Group Q] [Group Q'] {A : Q → F} {A' : Q' → F} {s : Std Q' A'} {y : Typ} {c : Bits} (k : Chart s y c)
    (σ : Q ≃* Q') (h : ∀ q, A' (σ q) = A q) : Chart (s.comap σ h) y c where
  X i q := k.X i (σ q)
  W m q := k.W m (σ q)
  two := k.two
  two' := k.two'
  X_mul i p q := by rw [map_mul,k.X_mul]
  X_span q hq := (Std.mem_iff σ 1 q).mp (k.X_span _ hq)
  X_sur v := by
    obtain ⟨q,hq⟩ := k.X_sur v
    exact ⟨σ.symm q,fun i hi => by rw [σ.apply_symm_apply]; exact hq i hi⟩
  W_mul m p hp q hq := by rw [map_mul,k.W_mul m _ ((Std.mem_iff σ 1 p).mpr hp) _ ((Std.mem_iff σ 1 q).mpr hq)]
  W_t m hm := by change k.W m (σ (σ.symm s.t)) = 0; rw [σ.apply_symm_apply]; exact k.W_t m hm
  W_span q hq h1 h2 := σ.map_eq_one_iff.mp (k.W_span _ ((Std.mem_iff σ 1 q).mpr hq) h1 h2)
  W_sur v := by
    obtain ⟨q,hq,h1,h2⟩ := k.W_sur v
    refine ⟨σ.symm q,(Std.mem_iff σ 1 _).mp (by rw [σ.apply_symm_apply]; exact hq),?_,fun m hm => by rw [σ.apply_symm_apply]; exact h2 m hm⟩
    change s.k (σ (σ.symm q)) = 0; rw [σ.apply_symm_apply]; exact h1
  X0 q := (k.X0 _).trans (h q)
  X1 q := k.X1 _
  W0 q hq := k.W0 _ ((Std.mem_iff σ 1 q).mpr hq)
  W1 q hq := k.W1 _ ((Std.mem_iff σ 1 q).mpr hq)
  hC q := k.hC _
  h2 q := by rw [map_pow]; exact k.h2 _
  h3 q := by rw [map_pow]; exact k.h3 _

end Gruppen2048.Chain.Two.Duo
