module

public import Gruppen2048.ChainKernLanes

/-! # Bahnen über einem Basisraum

Die Masken werden auf F₂^r abgebildet; jede Bahn wird auf Fasern über Wurzeln gefaltet und dort nach Verschiebungen
gekürzt. Alle Bedingungen sind lineare Gleichungen auf Basisvektoren. Affine Räume der Dimension m stehen homogen als
Zahlen mit gesetztem Bit m. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.PC Gruppen2048.Flat
open Gruppen2048.Flat.Mask (Word act edge Orbits)

abbrev app := applyBits

/-- Faser über einer Wurzel: Schnitt E, Verschiebungen T mit Schleifen, Koeffizienten D, induzierte Schritte S. -/
structure Root where
  b : ℕ
  n : ℕ
  E : List ℕ
  T : List ℕ
  D : List ℕ
  loops : List (List ℕ)
  S : List (List ℕ × Word × List ℕ)
  deriving Inhabited

structure Fold where
  r : ℕ
  n : ℕ
  M : List ℕ
  N : List ℕ
  A : List (List ℕ)
  G : List (List ℕ)
  C : List (List ℕ)
  ro : List ℕ
  par : List ℕ
  dep : List ℕ
  tb : List (List (ℕ × ℕ × ℕ))
  roots : List Root

/-- Zahl mit gesetztem höchsten Bit m. -/
def Hom (m x : ℕ) : Prop := x < 2^(m+1) ∧ x.testBit m = true

def idc (n : ℕ) : List ℕ := (List.range n).map (2^·)

/-- Spalten bilden homogene Punkte auf homogene Punkte ab. -/
def homB (n m : ℕ) (V : List ℕ) : Bool := V.length == n+1 && (List.range n).all (fun j => decide (V.getD j 0 < 2^m)) &&
  decide (V.getD n 0 < 2^(m+1)) && (V.getD n 0).testBit m

theorem app_zero (V : List ℕ) : app V 0 = 0 := applyBits_zero' V
theorem app_xor (V : List ℕ) (a b : ℕ) : app V (a ^^^ b) = app V a ^^^ app V b := applyBits_xor' V a b
theorem app_pow (V : List ℕ) (j : ℕ) (h : j < V.length) : app V (2^j) = V.getD j 0 := by
  rw [app,applyBits_pow V j h,List.getD,List.getElem?_eq_getElem h]; rfl

/-- Gleichheit additiver Funktionen auf den ersten n Stellen. -/
theorem ext_low {f g : ℕ → ℕ} (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (n : ℕ)
    (h : ∀ j < n, f (2^j) = g (2^j)) : ∀ x < 2^n, f x = g x := by
  have f0 : f 0 = 0 := by have := hf 0 0; rwa [Nat.xor_self,Nat.xor_self] at this
  have g0 : g 0 = 0 := by have := hg 0 0; rwa [Nat.xor_self,Nat.xor_self] at this
  induction n with
  | zero => intro x hx; rw [show x = 0 by omega,f0,g0]
  | succ n ih =>
    intro x hx
    have ih := ih fun j hj => h j (by omega)
    rcases Nat.lt_or_ge x (2^n) with h1 | h1
    · exact ih x h1
    · have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 hx
      rw [split_top hx ht,hf,hg,ih _ (Nat.mod_lt _ (Nat.two_pow_pos _)),h n (by omega)]

theorem low_gen {m : ℕ} (cs : List ℕ) (k n : ℕ) (h : ∀ c ∈ cs.take k, c < 2^m) (hn : n < 2^k) : applyBits cs n < 2^m := by
  induction cs generalizing k n with
  | nil => exact Nat.two_pow_pos _
  | cons c cs ih =>
    cases k with
    | zero => rw [show n = 0 by simpa using hn,applyBits_zero']; exact Nat.two_pow_pos _
    | succ k =>
      rw [List.take_succ_cons,List.forall_mem_cons] at h
      have h1 := ih k (n>>>1) h.2 (by rw [Nat.shiftRight_eq_div_pow]; rw [pow_succ] at hn; omega)
      rw [applyBits]
      split
      · exact Nat.xor_lt_two_pow h.1 h1
      · rwa [Nat.zero_xor]

theorem hom_app {n m : ℕ} {V : List ℕ} (h : homB n m V = true) {x : ℕ} (hx : Hom n x) : Hom m (app V x) := by
  simp only [homB,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have low : ∀ z < 2^n, app V z < 2^m := fun z hz => by
    refine low_gen V n z (fun c hc => ?_) hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    rw [List.length_take,h1] at hi
    have := h2 i (by omega)
    rw [List.getD,List.getElem?_eq_getElem (by omega : i < V.length)] at this
    rw [List.getElem_take]; exact this
  rw [split_top hx.1 hx.2,app_xor,app_pow V n (by omega)]
  have l := low (x % 2^n) (Nat.mod_lt _ (Nat.two_pow_pos _))
  exact ⟨Nat.xor_lt_two_pow (lt_trans l (Nat.pow_lt_pow_right (by decide) (by omega))) h3,
    by rw [Nat.testBit_xor,Nat.testBit_lt_two_pow l,h4]; rfl⟩

theorem app_map (f : ℕ → ℕ) (h0 : f 0 = 0) (hf : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (V : List ℕ) (x : ℕ) : f (app V x) = app (V.map f) x :=
  applyBits_map f h0 hf V x

theorem app_app (U V : List ℕ) (x : ℕ) : app U (app V x) = app (V.map (app U)) x := app_map _ (app_zero U) (app_xor U) V x

def plus (U V : List ℕ) : List ℕ := List.zipWith (· ^^^ ·) U V

theorem app_plus (U V : List ℕ) (h : U.length = V.length) (x : ℕ) : app (plus U V) x = app U x ^^^ app V x := by
  induction U generalizing V x with
  | nil => cases V with
    | nil => exact (Nat.xor_self 0).symm
    | cons => simp at h
  | cons u U ih =>
    cases V with
    | nil => simp at h
    | cons v V =>
      change (if x.testBit 0 then u ^^^ v else 0) ^^^ app (plus U V) (x >>> 1) = ((if x.testBit 0 then u else 0) ^^^ app U (x >>> 1)) ^^^ ((if x.testBit 0 then v else 0) ^^^ app V (x >>> 1))
      rw [ih V (by simpa using h)]
      refine Nat.eq_of_testBit_eq fun i => ?_
      split
      · simp only [Nat.testBit_xor]
        cases u.testBit i <;> cases v.testBit i <;> cases (app U (x >>> 1)).testBit i <;> cases (app V (x >>> 1)).testBit i <;> rfl
      · simp only [Nat.zero_xor]

theorem app_idc {n v : ℕ} (h : v < 2^n) : app (idc n) v = v := by
  refine ext_low (f := app (idc n)) (g := id) (app_xor _) (fun _ _ => rfl) n (fun j hj => ?_) v h
  rw [app_pow _ j (by simpa [idc] using hj)]; simp [idc,List.getD,hj]

namespace Fold

variable (F : Fold)

def m : ℕ := F.r + F.n
def g (k : ℕ) : List ℕ := F.G.getD k []
def top (k b : ℕ) : ℕ := app (F.g k) (b ^^^ 2^F.m)
def nb (k b : ℕ) : ℕ := F.top k b % 2^F.r
/-- Wirkung von Schritt k auf die Faser über b. -/
def a (k b : ℕ) : List ℕ := (((F.g k).drop F.r).take F.n).map (· >>> F.r) ++ [F.top k b >>> F.r]
def c (b : ℕ) : List ℕ := F.C.getD b []
def root (i : ℕ) : Root := F.roots.getD i default
def q (b : ℕ) : ℕ := F.ro.getD b 0
/-- Schritt auf der gekürzten Faser; 0 ist die Ruhe. -/
def s (i : ℕ) : ℕ → List ℕ
  | 0 => idc ((F.root i).n+1)
  | j+1 => ((F.root i).S.getD j ([],[],[])).1

def words (i : ℕ) : List Word := (F.root i).S.map fun s => s.2.1

def walk : List ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], b, V => (b,V)
  | k::p, b, V => walk p (F.nb k b) (V.map (app (F.a k b)))

def frameB (gs : List Word) : Bool :=
  homB F.m F.m F.M && homB F.m F.m F.N && F.M.map (app F.N) == idc (F.m+1) && F.N.map (app F.M) == idc (F.m+1) &&
    F.A.length == gs.length && (List.range gs.length).all (fun k => fitsWord F.m (F.A.getD k []) (gs.getD k []) && homB F.m F.m (F.A.getD k [])) &&
    F.G == F.A.map (fun A => F.N.map fun z => app F.M (app A z)) &&
    (List.range gs.length).all fun k => (List.range F.n).all fun j => (F.g k).getD (F.r+j) 0 % 2^F.r == 0

def baseAt (b : ℕ) : Bool :=
  decide (F.q b < F.roots.length) && homB F.n (F.root (F.q b)).n (F.c b) && (F.tb.getD b []).map Prod.fst == List.range F.G.length &&
    (F.tb.getD b []).all fun p => F.nb p.1 b == p.2.1 && F.q p.2.1 == F.q b && decide (p.2.2 ≤ (F.root (F.q b)).S.length) &&
      same (F.n+1) (F.c p.2.1) (F.a p.1 b) (F.s (F.q b) p.2.2) (F.c b)

def baseB : Bool := (List.range (2^F.r)).all F.baseAt

/-- Zusammensetzen aus Stücken zu je t Basispunkten. -/
theorem baseB_of (t : ℕ) (ht : 0 < t) (h : ∀ j, j*t < 2^F.r → (List.range' (j*t) t).all F.baseAt = true) : F.baseB = true := by
  refine List.all_eq_true.mpr fun b hb => ?_
  have e := Nat.div_add_mod b t
  have l := Nat.mod_lt b ht
  rw [Nat.mul_comm] at e
  exact List.all_eq_true.mp (h (b/t) (by have := List.mem_range.mp hb; omega)) b (List.mem_range'_1.mpr (by omega))

def treeB : Bool := (List.range (2^F.r)).all fun b => b == (F.root (F.q b)).b ||
  let k := F.par.getD b 0
  decide (k < F.G.length) && same (F.n+1) (F.c (F.nb k b)) (F.a k b) (idc ((F.root (F.q b)).n+1)) (F.c b) && decide (F.dep.getD (F.nb k b) 0 < F.dep.getD b 0)

def pathB (p : List ℕ) : Bool := p.all fun k => decide (k < F.G.length)

def rootB (i : ℕ) : Bool :=
  let R := F.root i
  let I := idc (F.n+1)
  decide (R.b < 2^F.r) && F.q R.b == i && homB R.n F.n R.E && R.E.map (app (F.c R.b)) == idc (R.n+1) &&
    R.loops.length == R.T.length &&
    (List.range R.T.length).all (fun l => F.pathB (R.loops.getD l []) && F.walk (R.loops.getD l []) R.b I == (R.b,idc F.n ++ [2^F.n ^^^ R.T.getD l 0])) &&
    R.D.length == F.n+1 && (F.c R.b).length == F.n+1 && plus (R.D.map (app R.T)) ((F.c R.b).map (app R.E)) == I &&
    R.S.all fun s => fitsWord R.n s.1 s.2.1 && F.pathB s.2.2 && (let w := F.walk s.2.2 R.b I
      w.1 == R.b && same (F.n+1) (F.c R.b) w.2 s.1 (F.c R.b))

variable {F} {gs : List Word}

/-- Bahn eines Punkts in neuen Koordinaten. -/
def orb (F : Fold) (gs : List Word) (y : ℕ) : Orbits F.m gs := Quot.mk _ ⟨app F.N y % 2^F.m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def pack (F : Fold) (b v : ℕ) : ℕ := b ^^^ v <<< F.r

theorem shl_xor (a b r : ℕ) : (a ^^^ b) <<< r = a <<< r ^^^ b <<< r := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_xor,Nat.testBit_shiftLeft]; cases decide (i ≥ r) <;> simp

theorem pack_hom {b v : ℕ} (hb : b < 2^F.r) (hv : Hom F.n v) : Hom F.m (F.pack b v) := by
  have h1 : v <<< F.r < 2^(F.m+1) := by
    rw [Nat.shiftLeft_eq,m,show F.r+F.n+1 = (F.n+1)+F.r by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hv.1 (Nat.two_pow_pos _)
  have h2 : b < 2^(F.m+1) := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by unfold m; omega))
  refine ⟨Nat.xor_lt_two_pow h2 h1,?_⟩
  rw [pack,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by unfold m; omega)))]
  simp only [m,Bool.false_xor,Nat.add_sub_cancel_left,hv.2,Bool.and_true]
  exact decide_eq_true (Nat.le_add_right _ _)

theorem pack_low {b v : ℕ} (hb : b < 2^F.r) : F.pack b v % 2^F.r = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow,pack,Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases h : i < F.r
  · simp [h,not_le.mpr h]
  · rw [decide_eq_false h,Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))]; rfl

theorem pack_high {b v : ℕ} (hb : b < 2^F.r) : F.pack b v >>> F.r = v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_shiftRight,pack,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp

theorem pack_self (y : ℕ) : F.pack (y % 2^F.r) (y >>> F.r) = y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [pack,Nat.testBit_xor,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : i < F.r
  · simp [h,not_le.mpr h]
  · simp [h,show F.r ≤ i by omega]

theorem high_hom {y : ℕ} (hy : Hom F.m y) : Hom F.n (y >>> F.r) := by
  refine ⟨?_,by rw [Nat.testBit_shiftRight]; exact hy.2⟩
  rw [Nat.shiftRight_eq_div_pow]
  refine Nat.div_lt_of_lt_mul ?_
  rw [← pow_add]; exact hy.1

/-- Entfaltete Rahmenbedingungen. -/
structure Frame (F : Fold) (gs : List Word) : Prop where
  hM : homB F.m F.m F.M = true
  hN : homB F.m F.m F.N = true
  nm : ∀ x < 2^(F.m+1), app F.N (app F.M x) = x
  mn : ∀ x < 2^(F.m+1), app F.M (app F.N x) = x
  len : F.G.length = gs.length
  fit : ∀ k < gs.length, fitsWord F.m (F.A.getD k []) (gs.getD k []) = true ∧ homB F.m F.m (F.A.getD k []) = true
  g_eq : ∀ k < gs.length, ∀ y, app (F.g k) y = app F.M (app (F.A.getD k []) (app F.N y))
  low : ∀ k < gs.length, ∀ j < F.n, (F.g k).getD (F.r+j) 0 % 2^F.r = 0
  g_len : ∀ k < gs.length, (F.g k).length = F.m+1

theorem frame (h : F.frameB gs = true) : Frame F gs := by
  simp only [frameB,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  have gk (k) (hk : k < gs.length) : F.g k = F.N.map fun z => app F.M (app (F.A.getD k []) z) := by
    unfold g; rw [h7]; simp [List.getD,List.getElem?_eq_getElem (show k < F.A.length by omega)]
  have nl : F.N.length = F.m+1 := by simp only [homB,Bool.and_eq_true,beq_iff_eq] at h2; exact h2.1.1.1
  refine ⟨h1,h2,fun x hx => by rw [app_app,h3,app_idc hx],fun x hx => by rw [app_app,h4,app_idc hx],
    by rw [h7,List.length_map,h5],h6,fun k hk y => ?_,h8,fun k hk => by rw [gk k hk,List.length_map,nl]⟩
  rw [gk k hk]
  exact (applyBits_map (fun z => app F.M (app (F.A.getD k []) z)) (by simp only [app_zero]) (fun a b => by simp only [app_xor]) F.N y).symm

namespace Frame

variable (H : Frame F gs)
include H

theorem step_hom {k : ℕ} (hk : k < gs.length) {y : ℕ} (hy : Hom F.m y) : Hom F.m (app (F.g k) y) := by
  rw [H.g_eq k hk]; exact hom_app H.hM (hom_app (H.fit k hk).2 (hom_app H.hN hy))

theorem orb_step {k : ℕ} (hk : k < gs.length) {y : ℕ} (hy : Hom F.m y) : orb F gs (app (F.g k) y) = orb F gs y := by
  refine (Quot.sound ⟨gs.getD k [],?_,?_⟩).symm
  · rw [List.getD,List.getElem?_eq_getElem hk]; exact List.getElem_mem hk
  · refine Fin.ext ?_
    rw [act_val]
    have hz := hom_app H.hN hy
    have h1 := fitsWord_sound (H.fit k hk).1 (app F.N y % 2^F.m) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [← split_top hz.1 hz.2] at h1
    have h2 : app F.N (app (F.g k) y) = app (F.A.getD k []) (app F.N y) := by
      rw [H.g_eq k hk]; exact H.nm _ (hom_app (H.fit k hk).2 hz).1
    change _ = app F.N (app (F.g k) y) % 2^F.m
    rw [h2]
    have h3 : tilts F.m (gs.getD k []) (app F.N y % 2^F.m) < 2^F.m := by
      have := (act F.m (gs.getD k []) ⟨app F.N y % 2^F.m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).isLt
      rwa [act_val] at this
    rw [show app (F.A.getD k []) (app F.N y) = _ from h1]
    exact (top_bit h3).2.symm

end Frame

/-- Entfaltete Bedingungen an Wurzel und Baum. -/
structure Good (F : Fold) (gs : List Word) : Prop extends Frame F gs where
  base : F.baseB = true
  tree : F.treeB = true
  rts : ∀ i < F.roots.length, F.rootB i = true

namespace Good

variable (H : Good F gs)
include H

theorem b1 {b : ℕ} (hb : b < 2^F.r) : F.q b < F.roots.length ∧ homB F.n (F.root (F.q b)).n (F.c b) = true ∧
    ∀ k < gs.length, F.q (F.nb k b) = F.q b ∧ ∃ w ≤ (F.root (F.q b)).S.length,
      ∀ x, app (F.c (F.nb k b)) (app (F.a k b) x) = app (F.s (F.q b) w) (app (F.c b) x) := by
  have h := List.all_eq_true.mp H.base b (List.mem_range.mpr hb)
  simp only [baseAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,fun k hk => ?_⟩
  have hm : k ∈ (F.tb.getD b []).map Prod.fst := by rw [h.1.2,H.len]; exact List.mem_range.mpr hk
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h.2 p hp
  rw [h1]
  exact ⟨h2,p.2.2,h3,fun x => by rw [app_app,app_app,same_sound h4]⟩

theorem step {k b v : ℕ} (hk : k < gs.length) (hb : b < 2^F.r) (hv : Hom F.n v) :
    app (F.g k) (F.pack b v) = F.pack (F.nb k b) (app (F.a k b) v) ∧ F.nb k b < 2^F.r ∧ Hom F.n (app (F.a k b) v) := by
  have e0 : F.pack b v = (b ^^^ 2^F.m) ^^^ (v % 2^F.n) <<< F.r := by
    conv_lhs => rw [split_top hv.1 hv.2]
    rw [pack,shl_xor,show 2^F.n <<< F.r = 2^F.m by rw [Nat.shiftLeft_eq,← pow_add,m,Nat.add_comm],Nat.xor_comm ((v % 2^F.n) <<< F.r),Nat.xor_assoc]
  have hv0 : v % 2^F.n < 2^F.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have col (j) (hj : j < F.n) : app (F.g k) (2^j <<< F.r) = (F.g k).getD (F.r+j) 0 := by
    rw [Nat.shiftLeft_eq,← pow_add,Nat.add_comm]; exact app_pow _ _ (by rw [H.g_len k hk,m]; omega)
  have e1 : app (F.g k) ((v % 2^F.n) <<< F.r) % 2^F.r = 0 :=
    ext_low (f := fun z => app (F.g k) (z <<< F.r) % 2^F.r) (g := fun _ => 0) (fun a b => by simp only [shl_xor,app_xor,Nat.xor_mod_two_pow])
      (fun _ _ => (Nat.xor_self 0).symm) F.n (fun j hj => by rw [col j hj]; exact H.low k hk j hj) _ hv0
  have gl := H.g_len k hk
  have gt : (((F.g k).drop F.r).take F.n).length = F.n := by rw [List.length_take,List.length_drop,gl,m]; omega
  have al : (F.a k b).length = F.n+1 := by rw [a,List.length_append,List.length_map,gt]; rfl
  have e2 : app (F.g k) ((v % 2^F.n) <<< F.r) >>> F.r = app (F.a k b) (v % 2^F.n) :=
    ext_low (f := fun z => app (F.g k) (z <<< F.r) >>> F.r) (g := app (F.a k b)) (fun a b => by simp only [shl_xor,app_xor,Nat.shiftRight_xor_distrib])
      (app_xor _) F.n (fun j hj => by
        rw [col j hj,app_pow _ j (by omega),a,List.getD,List.getD,List.getElem?_append_left (by rw [List.length_map,gt]; exact hj),
          List.getElem?_map,List.getElem?_take_of_lt hj,List.getElem?_drop]
        cases (F.g k)[F.r+j]? <;> simp) _ hv0
  have e3 : app (F.a k b) (2^F.n) = F.top k b >>> F.r := by
    rw [app_pow _ F.n (by omega),a,List.getD,List.getElem?_append_right (by rw [List.length_map,gt]),List.length_map,gt,Nat.sub_self]; rfl
  have hY := H.step_hom hk (pack_hom hb hv)
  have l1 : app (F.g k) (F.pack b v) % 2^F.r = F.nb k b := by
    rw [e0,app_xor,Nat.xor_mod_two_pow,e1,Nat.xor_zero]; rfl
  have l2 : app (F.g k) (F.pack b v) >>> F.r = app (F.a k b) v := by
    rw [e0,app_xor,Nat.shiftRight_xor_distrib,e2]
    conv_rhs => rw [split_top hv.1 hv.2,app_xor,e3]
    exact Nat.xor_comm _ _
  refine ⟨?_,Nat.mod_lt _ (Nat.two_pow_pos _),by rw [← l2]; exact high_hom hY⟩
  rw [← l1,← l2,pack_self]

theorem walk_orb (p : List ℕ) (hp : F.pathB p = true) (b : ℕ) (hb : b < 2^F.r) (V : List ℕ) (hV : ∀ v, Hom F.n v → Hom F.n (app V v)) :
    (F.walk p b V).1 < 2^F.r ∧ ∀ v, Hom F.n v → Hom F.n (app (F.walk p b V).2 v) ∧
      orb F gs (F.pack b (app V v)) = orb F gs (F.pack (F.walk p b V).1 (app (F.walk p b V).2 v)) := by
  induction p generalizing b V with
  | nil => exact ⟨hb,fun v hv => ⟨hV v hv,rfl⟩⟩
  | cons k p ih =>
    simp only [pathB,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    have hk : k < gs.length := by rw [← H.len]; exact hp.1
    have e (v) : app (V.map (app (F.a k b))) v = app (F.a k b) (app V v) := (applyBits_map _ (app_zero _) (app_xor _) V v).symm
    obtain ⟨i1,i2⟩ := ih hp.2 (F.nb k b) (Nat.mod_lt _ (Nat.two_pow_pos _)) (V.map (app (F.a k b)))
      fun v hv => by rw [e]; exact (H.step hk hb (hV v hv)).2.2
    refine ⟨i1,fun v hv => ⟨(i2 v hv).1,Eq.trans ?_ (i2 v hv).2⟩⟩
    rw [e,← (H.step hk hb (hV v hv)).1]
    exact (H.orb_step hk (pack_hom hb (hV v hv))).symm

/-- Entfaltete Wurzelbedingungen. -/
theorem r1 {i : ℕ} (hi : i < F.roots.length) : let R := F.root i
    R.b < 2^F.r ∧ F.q R.b = i ∧ homB R.n F.n R.E = true ∧ (∀ x < 2^(R.n+1), app (F.c R.b) (app R.E x) = x) ∧
    (∀ t ∈ R.T, ∀ v, Hom F.n v → Hom F.n (v ^^^ t) ∧ orb F gs (F.pack R.b v) = orb F gs (F.pack R.b (v ^^^ t))) ∧
    (∀ x < 2^(F.n+1), app R.T (app R.D x) = x ^^^ app R.E (app (F.c R.b) x)) ∧
    ∀ s ∈ R.S, fitsWord R.n s.1 s.2.1 = true ∧ ∀ v, Hom F.n v → ∃ v', Hom F.n v' ∧ orb F gs (F.pack R.b v) = orb F gs (F.pack R.b v') ∧
      app (F.c R.b) v' = app s.1 (app (F.c R.b) v) := by
  intro R
  have h := H.rts i hi
  simp only [rootB,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h9⟩,h10⟩,h7⟩,h8⟩ := h
  have hI : ∀ v, Hom F.n v → Hom F.n (app (idc (F.n+1)) v) := fun v hv => by rw [app_idc hv.1]; exact hv
  refine ⟨h1,h2,h3,fun x hx => by rw [app_app,h4,app_idc hx],fun t ht v hv => ?_,
    fun x hx => ?_,fun s hs => ?_⟩
  · obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨k1,k2⟩ := h6 l hl
    have := (H.walk_orb _ k1 _ h1 _ hI).2 v hv
    rw [k2,app_idc hv.1] at this
    have e : app (idc F.n ++ [2^F.n ^^^ R.T.getD l 0]) v = v ^^^ R.T[l] := by
      have il : (idc F.n).length = F.n := by simp [idc]
      have lowpart : ∀ z < 2^F.n, app (idc F.n ++ [2^F.n ^^^ R.T.getD l 0]) z = z :=
        ext_low (g := id) (app_xor _) (fun _ _ => rfl) F.n fun j hj => by
          rw [app_pow _ j (by simp [il]; omega),List.getD,List.getElem?_append_left (by omega)]; simp [idc,hj]
      conv_lhs => rw [split_top hv.1 hv.2,app_xor,lowpart _ (Nat.mod_lt _ (Nat.two_pow_pos _)),app_pow _ F.n (by simp [il])]
      rw [List.getD,List.getElem?_append_right (by omega),il]
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
      rw [← Nat.xor_assoc,← split_top hv.1 hv.2,List.getD,List.getElem?_eq_getElem hl]; rfl
    rw [e] at this; exact this
  · have e := app_plus (R.D.map (app R.T)) ((F.c R.b).map (app R.E)) (by rw [List.length_map,List.length_map,h9,h10]) x
    rw [h7,app_idc hx,← app_app,← app_app] at e
    have e2 := congrArg (· ^^^ app R.E (app (F.c R.b) x)) e
    simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at e2
    exact e2.symm
  · obtain ⟨⟨k1,k2⟩,k3,k4⟩ := h8 s hs
    refine ⟨k1,fun v hv => ?_⟩
    have := (H.walk_orb _ k2 _ h1 _ hI).2 v hv
    rw [k3,app_idc hv.1] at this
    exact ⟨_,this.1,this.2,by rw [app_app,same_sound k4,← app_app]⟩

theorem r_sum {b : ℕ} (T : List ℕ) (hT : ∀ t ∈ T, ∀ v, Hom F.n v → Hom F.n (v ^^^ t) ∧ orb F gs (F.pack b v) = orb F gs (F.pack b (v ^^^ t)))
    (d v : ℕ) (hv : Hom F.n v) : orb F gs (F.pack b v) = orb F gs (F.pack b (v ^^^ app T d)) := by
  clear H
  induction T generalizing d v with
  | nil => simp [app,applyBits]
  | cons t T ih =>
    rw [List.forall_mem_cons] at hT
    rw [app,applyBits]
    split
    · rw [← Nat.xor_assoc]
      exact (hT.1 v hv).2.trans (ih hT.2 _ _ (hT.1 v hv).1)
    · rw [Nat.zero_xor]; exact ih hT.2 _ _ hv

/-- Jeder Punkt hängt mit seinem gefalteten Bild zusammen. -/
theorem fold_eq (N : ℕ) : ∀ b < 2^F.r, F.dep.getD b 0 ≤ N → ∀ v, Hom F.n v →
    orb F gs (F.pack b v) = orb F gs (F.pack (F.root (F.q b)).b (app (F.root (F.q b)).E (app (F.c b) v))) := by
  induction N with
  | zero | succ N ih =>
    all_goals
      intro b hb hN v hv
      have ht := List.all_eq_true.mp H.tree b (List.mem_range.mpr hb)
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ht
      obtain ⟨q1,q2,q3⟩ := H.b1 hb
      rcases ht with h | ⟨⟨h1,h2⟩,h3⟩
      · obtain ⟨_,_,_,_,r5,r6,_⟩ := H.r1 q1
        have := H.r_sum _ r5 (app (F.root (F.q b)).D v) v hv
        rw [r6 v hv.1,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,← h] at this
        rw [this]; congr 2
      · first
        | exfalso; omega
        | have hk : F.par.getD b 0 < gs.length := by rw [← H.len]; exact h1
          obtain ⟨s1,s2,s3⟩ := H.step hk hb hv
          have p1 := (q3 _ hk).1
          have h4 := ih _ s2 (by omega) _ s3
          rw [p1,app_app (F.c _) (F.a _ _),same_sound h2,← app_app,app_idc (hom_app q2 hv).1,← s1,H.orb_step hk (pack_hom hb hv)] at h4
          exact h4

end Good

/-- Marke: Nummer der Wurzel und Bahn auf der gekürzten Faser. -/
def spot (F : Fold) (i z : ℕ) : Σ i : ℕ, Orbits (F.root i).n (F.words i) := ⟨i,Quot.mk _ ⟨z % 2^(F.root i).n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

def label (F : Fold) (y : ℕ) := F.spot (F.q (y % 2^F.r)) (app (F.c (y % 2^F.r)) (y >>> F.r))

theorem spot_step {i j z : ℕ} (hj : j ≤ (F.root i).S.length) (hf : ∀ s ∈ (F.root i).S, fitsWord (F.root i).n s.1 s.2.1 = true)
    (hz : Hom (F.root i).n z) : F.spot i (app (F.s i j) z) = F.spot i z := by
  cases j with
  | zero => rw [s,app_idc hz.1]
  | succ j =>
    have hs : (F.root i).S.getD j ([],[],[]) ∈ (F.root i).S := by
      rw [List.getD,List.getElem?_eq_getElem (by omega : j < _)]; exact List.getElem_mem _
    set t := (F.root i).S.getD j ([],[],[]) with ht
    refine (congrArg (Sigma.mk i) (Quot.sound ⟨t.2.1,List.mem_map.mpr ⟨t,hs,rfl⟩,Fin.ext ?_⟩)).symm
    rw [act_val]
    have h1 := fitsWord_sound (hf t hs) (z % 2^(F.root i).n) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [← split_top hz.1 hz.2] at h1
    have h3 : tilts (F.root i).n t.2.1 (z % 2^(F.root i).n) < 2^(F.root i).n := by
      have := (act (F.root i).n t.2.1 ⟨z % 2^(F.root i).n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).isLt
      rwa [act_val] at this
    change _ = app (F.s i (j+1)) z % _
    rw [show app (F.s i (j+1)) z = _ from h1]
    exact (top_bit h3).2.symm

theorem Good.card (H : Good F gs) : Nat.card (Orbits F.m gs) = ∑ i : Fin F.roots.length, Nat.card (Orbits (F.root i).n (F.words i)) := by
  have lab_step {k y : ℕ} (hk : k < gs.length) (hy : Hom F.m y) : F.label (app (F.g k) y) = F.label y := by
    have hb : y % 2^F.r < 2^F.r := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hv := high_hom hy
    obtain ⟨s1,s2,s3⟩ := H.step hk hb hv
    rw [pack_self] at s1
    obtain ⟨q1,q2,q3⟩ := H.b1 hb
    obtain ⟨p1,w,p2,p3⟩ := q3 k hk
    unfold label
    rw [s1,pack_low s2,pack_high s2,p3,p1]
    exact spot_step p2 (fun s hs => ((H.r1 q1).2.2.2.2.2.2 s hs).1) (hom_app q2 hv)
  have hom_x (x : Fin (2^F.m)) : Hom F.m (x.val ^^^ 2^F.m) :=
    ⟨Nat.xor_lt_two_pow (lt_trans x.isLt (Nat.pow_lt_pow_right (by decide) (by omega))) (Nat.pow_lt_pow_right (by decide) (by omega)),(top_bit x.isLt).1⟩
  let inv : Orbits F.m gs → Σ i : ℕ, Orbits (F.root i).n (F.words i) := Quot.lift (fun x => F.label (app F.M (x.val ^^^ 2^F.m))) (by
    rintro x x' ⟨w,hw,rfl⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hw
    have h1 := (H.fit k hk).1
    rw [show gs.getD k [] = gs[k] by rw [List.getD,List.getElem?_eq_getElem hk]; rfl] at h1
    have h2 := fitsWord_sound h1 x.val x.isLt
    rw [act_val,← h2]
    refine (lab_step hk (hom_app H.hM (hom_x x))).symm.trans (congrArg _ ?_)
    rw [H.g_eq k hk,H.nm _ (hom_x x).1])
  have inv_orb {y : ℕ} (hy : Hom F.m y) : inv (orb F gs y) = F.label y := by
    change F.label (app F.M (app F.N y % 2^F.m ^^^ 2^F.m)) = _
    have := hom_app H.hN hy
    rw [← split_top this.1 this.2,H.mn _ hy.1]
  have hom_w {i : ℕ} (w : Fin (2^(F.root i).n)) : Hom (F.root i).n (w.val ^^^ 2^(F.root i).n) :=
    ⟨Nat.xor_lt_two_pow (lt_trans w.isLt (Nat.pow_lt_pow_right (by decide) (by omega))) (Nat.pow_lt_pow_right (by decide) (by omega)),(top_bit w.isLt).1⟩
  let up (o : Σ i : Fin F.roots.length, Orbits (F.root i).n (F.words i)) : Orbits F.m gs :=
    Quot.lift (fun w : Fin (2^(F.root o.1).n) => orb F gs (F.pack (F.root o.1).b (app (F.root o.1).E (w.val ^^^ 2^(F.root o.1).n)))) (by
      obtain ⟨i,o⟩ := o
      rintro w w' ⟨u,hu,rfl⟩
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
      obtain ⟨r1,r2,r3,r4,_,_,r7⟩ := H.r1 i.isLt
      obtain ⟨f1,f2⟩ := r7 s hs
      obtain ⟨v',v1,v2,v3⟩ := f2 _ (hom_app r3 (hom_w w))
      refine v2.trans ?_
      have h1 := H.fold_eq _ _ r1 le_rfl v' v1
      rw [r2,v3,r4 _ (hom_w w).1,show app s.1 _ = _ from fitsWord_sound f1 w.val w.isLt,← act_val] at h1
      exact h1) o.2
  have inv_up (o) : inv (up o) = ⟨o.1.val,o.2⟩ := by
    obtain ⟨i,o⟩ := o
    obtain ⟨w,rfl⟩ := Quot.exists_rep o
    obtain ⟨r1,r2,r3,r4,_⟩ := H.r1 i.isLt
    have hv := hom_app r3 (hom_w w)
    refine (inv_orb (pack_hom r1 hv)).trans ?_
    unfold label
    rw [pack_low r1,pack_high r1,r4 _ (hom_w w).1,r2]
    exact congrArg (Sigma.mk i.val) (congrArg _ (Fin.ext (top_bit w.isLt).2))
  have bij : Function.Bijective up := by
    constructor
    · intro o o' h
      have h1 := congrArg inv h
      rw [inv_up,inv_up] at h1
      obtain ⟨⟨i,hi⟩,o⟩ := o
      obtain ⟨⟨i',hi'⟩,o'⟩ := o'
      cases h1; rfl
    · intro z
      obtain ⟨x,rfl⟩ := Quot.exists_rep z
      let y := app F.M (x.val ^^^ 2^F.m)
      have hy : Hom F.m y := hom_app H.hM (hom_x x)
      have hb : y % 2^F.r < 2^F.r := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hv := high_hom hy
      obtain ⟨q1,q2,_⟩ := H.b1 hb
      have hz := hom_app q2 hv
      refine ⟨⟨⟨F.q (y % 2^F.r),q1⟩,Quot.mk _ ⟨app (F.c (y % 2^F.r)) (y >>> F.r) % 2^(F.root (F.q (y % 2^F.r))).n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩,?_⟩
      change orb F gs (F.pack _ (app _ (_ ^^^ _))) = _
      rw [← split_top hz.1 hz.2,← H.fold_eq _ _ hb le_rfl _ hv,pack_self]
      refine congrArg (Quot.mk _) (Fin.ext ?_)
      change app F.N (app F.M (x.val ^^^ 2^F.m)) % 2^F.m = x.val
      rw [H.nm _ (hom_x x).1]; exact (top_bit x.isLt).2
  have fin (i : Fin F.roots.length) : Finite (Orbits (F.root i).n (F.words i)) := Quot.finite _
  rw [← Nat.card_congr (Equiv.ofBijective up bij),Nat.card_sigma]

/-- Zählung aus den Zahlen der Wurzelfasern. -/
theorem count (F : Fold) (h1 : F.frameB gs = true) (h2 : F.baseB = true) (h3 : F.treeB = true) (h4 : ∀ i < F.roots.length, F.rootB i = true)
    (ns : List ℕ) (hl : F.roots.length = ns.length) (hn : ∀ i < ns.length, Nat.card (Orbits (F.root i).n (F.words i)) = ns.getD i 0) :
    Nat.card (Orbits F.m gs) = ns.sum := by
  rw [Good.card ⟨frame h1,h2,h3,h4⟩]
  have e (i : Fin F.roots.length) : Nat.card (Orbits (F.root i).n (F.words i)) = ns.getD i.val 0 := hn i.val (by rw [← hl]; exact i.isLt)
  rw [Finset.sum_congr rfl fun i _ => e i,hl,← List.sum_ofFn]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i a b => ?_)
  simp [List.getD,List.getElem?_eq_getElem b]

end Fold
end Gruppen2048.Chain.Two
