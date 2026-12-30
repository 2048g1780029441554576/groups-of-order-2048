module

public import Gruppen2048.ChainKernBasis

/-! # Marken auf (Q,A), Wechsel der Marke und Bahnen der Masken -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.PC Gruppen2048.PC.Mark Gruppen2048.PC.Plane
open Gruppen2048.Flat.Mask (Word act edge Orbits)

variable {Q Q' : Type} [Group Q] [Group Q'] {a : Base Q} {a' : Base Q'} {r : Row} {rs : PC.Code}

namespace Base

def ker (a : Base Q) : Subgroup Q where
  carrier := {q | a.c q = 0}
  one_mem' := a.one
  mul_mem' := fun {x y} hx hy => by change a.c (x*y) = 0; rw [a.mul,hx,hy,add_zero]
  inv_mem' := fun {x} hx => by change a.c x⁻¹ = 0; rw [a.inv]; exact hx

def restr (a : Base Q) (j : Q → Q → F) : a.ker → a.ker → F := fun p q => j p q

theorem Law.restr {j : Q → Q → F} (h : a.Law j) : Two.Law a.ker (a.restr j) :=
  ⟨fun x => h.1 x x.property,fun x => h.2.1 x x.property,fun x y z => h.2.2 x y z x.property y.property z.property⟩

/-- Einschränkung eines Isomorphismus auf die Kerne. -/
def kerEquiv (P : Q ≃* Q') (h : ∀ q, a'.c (P q) = a.c q) : a.ker ≃* a'.ker where
  toFun q := ⟨P q.val,(h q.val).trans q.property⟩
  invFun q := ⟨P.symm q.val,by have := h (P.symm q.val); rw [P.apply_symm_apply] at this; exact this.symm.trans q.property⟩
  left_inv q := Subtype.ext (P.symm_apply_apply q.val)
  right_inv q := Subtype.ext (P.apply_symm_apply q.val)
  map_mul' p q := Subtype.ext (map_mul P p.val q.val)

end Base

theorem relations_reflect {G H : Type} [Group G] [Group H] (f : G →* H) (hf : Function.Injective f) {rs : PC.Code} {xs : List G}
    (h : Relations rs (xs.map f)) : Relations rs xs := by
  induction rs generalizing xs with
  | nil => cases xs with
    | nil => trivial
    | cons x xs => exact h.elim
  | cons r rs ih =>
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      obtain ⟨h1,h2,h3⟩ := h
      refine ⟨ih h1,hf ?_,(List.map_injective_iff.mpr hf) ?_⟩
      · rw [map_pow,← word_map]; exact h2
      · rw [List.map_map,List.map_map] at *
        refine Eq.trans ?_ (h3.trans ?_)
        · exact List.map_congr_left fun y _ => by simp
        · exact List.map_congr_left fun n _ => word_map f xs n

/-- Erzeuger von Q zur Präsentation r::rs, von denen genau der erste außerhalb des Kerns liegt. -/
structure Site (a : Base Q) (r : Row) (rs : PC.Code) where
  x : Q
  us : List a.ker
  hx : a.c x = 1
  pres : Presents (r::rs) (x :: us.map Subtype.val)

namespace Site

theorem char_word (x : Q) (hx : a.c x = 1) (us : List a.ker) (n : ℕ) :
    a.c (word (x :: us.map Subtype.val) n) = if n.testBit 0 then 1 else 0 := by
  have h1 (n) : a.c (word (us.map Subtype.val) n) = 0 := by
    have := word_map a.ker.subtype us n
    exact (congrArg a.c this).trans (word us n).property
  rw [word]
  split
  · rw [a.mul,h1,hx,zero_add]
  · exact h1 _

theorem inner (s : Site a r rs) : Presents rs s.us := by
  have h1 := s.pres.rels.1
  refine ⟨relations_reflect a.ker.subtype Subtype.val_injective h1,?_,?_⟩
  · intro n m h
    refine Fin.ext (s.pres.unique.tail n.isLt m.isLt ?_)
    have e (n) : word (s.us.map Subtype.val) n = (word s.us n).val := word_map a.ker.subtype s.us n
    rw [e,e]; exact congrArg Subtype.val h
  · intro q
    obtain ⟨n,hn⟩ := s.pres.bij.2 q.val
    have h2 := char_word s.x s.hx s.us n.val
    have hn : word (s.x :: s.us.map Subtype.val) n.val = q.val := hn
    rw [hn,show a.c q.val = 0 from q.property] at h2
    have h0 : n.val.testBit 0 = false := by
      cases hb : n.val.testBit 0
      · rfl
      · rw [hb] at h2; exact (zero_ne_one h2).elim
    refine ⟨⟨n.val >>> 1,?_⟩,Subtype.ext ?_⟩
    · have : n.val < 2^rs.length*2 := by have := n.isLt; simpa only [List.length_cons,pow_succ] using this
      rw [Nat.shiftRight_eq_div_pow]; omega
    · rw [word,h0,ite_eq_right (by decide)] at hn
      exact (word_map a.ker.subtype s.us _).symm.trans hn

def push (s : Site a r rs) (P : Q ≃* Q') (h : ∀ q, a'.c (P q) = a.c q) : Site a' r rs where
  x := P s.x
  us := s.us.map (Base.kerEquiv P h)
  hx := (h _).trans s.hx
  pres := by
    have := s.pres.map_equiv P
    rw [List.map_cons,List.map_map] at this
    rw [List.map_map]; exact this

/-- Zwischen je zwei Marken derselben Präsentation gibt es einen Isomorphismus. -/
theorem link (s : Site a r rs) (s' : Site a' r rs) : ∃ (P : Q ≃* Q') (h : ∀ q, a'.c (P q) = a.c q), s.push P h = s' := by
  let P := s.pres.mulEquiv s'.pres
  have hm := s.pres.map_mulEquiv s'.pres
  have h : ∀ q, a'.c (P q) = a.c q := by
    intro q
    obtain ⟨n,rfl⟩ := s.pres.exists_word_eq q
    have h1 := word_map P.toMonoidHom (s.x :: s.us.map Subtype.val) n
    have h2 : (s.x :: s.us.map Subtype.val).map P.toMonoidHom = s'.x :: s'.us.map Subtype.val := hm
    rw [h2] at h1
    refine (congrArg a'.c h1).symm.trans ?_
    rw [char_word _ s'.hx,char_word _ s.hx]
  refine ⟨P,h,?_⟩
  rw [List.map_cons] at hm
  obtain ⟨m1,m2⟩ := List.cons.inj hm
  have m3 : s.us.map (Base.kerEquiv P h) = s'.us := by
    refine (List.map_injective_iff.mpr Subtype.val_injective) ?_
    rw [List.map_map,← m2,List.map_map]; rfl
  obtain ⟨x,us,_,_⟩ := s'
  simp only [push,Site.mk.injEq]
  exact ⟨m1,m3⟩

end Site

theorem pair_symm {H : Type} [Group H] {xs ys : List H} {b b' : ℕ} (h : PairModel rs xs ys b b') : PairModel rs ys xs b' b := by
  obtain ⟨A,i,π,ws,vs,z,h1,h2,h3,h4,h5⟩ := h
  exact ⟨A,i,π,vs,ws,z,h4,h5,h3,h1,h2⟩

theorem pair_sum {H : Type} [Group H] {xs ys : List H} (hp : Presents rs xs) (hq : Presents rs ys) (hb : Bounded rs)
    (bs ts : List ℕ) (hl : bs.length = ts.length) (h0 : PairModel rs xs ys 0 0) (h : ∀ q ∈ bs.zip ts, PairModel rs xs ys q.1 q.2) (n : ℕ) :
    PairModel rs xs ys (applyBits bs n) (applyBits ts n) := by
  induction bs generalizing ts n with
  | nil =>
    obtain rfl : ts = [] := by simpa using hl.symm
    exact h0
  | cons b bs ih =>
    cases ts with
    | nil => simp at hl
    | cons t ts =>
      rw [List.zip_cons_cons,List.forall_mem_cons] at h
      have h1 := ih ts (by simpa using hl) h.2 (n >>> 1)
      rw [applyBits,applyBits]
      split
      · exact PairModel.add h.1 h1 hp hq hb
      · rw [Nat.zero_xor,Nat.zero_xor]; exact h1

/-- Ein Erzeuger von Aut(Q,A): Bilder aller Erzeuger, Zeugen, Matrix auf den Masken, zugehöriges affines Wort. -/
structure Gen where
  img : List ℕ
  pre : List ℕ
  ws : List ℕ
  cs : List ℕ
  word : Word

def Gen.tail (g : Gen) : List ℕ := g.img.tail.map (· >>> 1)

def Gen.ok (r : Row) (rs : PC.Code) (bs : List ℕ) (m : ℕ) (g : Gen) : Bool :=
  quickMap (r::rs) (r::rs) g.img g.pre && decide (g.img.length = rs.length+1) && g.img[0]!.testBit 0 &&
    g.img.tail.all (fun n => !n.testBit 0) && packedCheck rs g.tail g.ws (bs.zip (g.cs.map (applyBits bs))) &&
    fitsWord m g.cs g.word && decide (bs.length = m+1) && (g.cs.take m).all (fun c => decide (c < 2^m)) &&
    decide (g.cs[m]! < 2^(m+1))

namespace Gen

variable {bs pv : List ℕ} {m : ℕ} {g : Gen}

theorem move (hg : g.ok r rs bs m = true) (hb : Bounded (r::rs)) (B : Basis rs bs pv) (s : Site a r rs) :
    ∃ (σ : Q ≃* Q) (h : ∀ q, a.c (σ q) = a.c q), (∀ n, σ (PC.word (s.x :: s.us.map Subtype.val) n) =
        PC.word (substW (s.x :: s.us.map Subtype.val) g.img) n) ∧
      ∀ n, PairModel rs s.us (s.push σ h).us (applyBits bs n) (applyBits bs (applyBits g.cs n)) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,_⟩,_⟩ := hg
  obtain ⟨q1,q2⟩ := quickMap_sound (show Realizes (r::rs) from ⟨Q,_,_,s.pres⟩) hb h1
  have hp := presents_substW s.pres rfl q1 q2
  obtain ⟨i0,img,he⟩ : ∃ i0 img, g.img = i0::img := by
    cases h : g.img with
    | nil => rw [h] at h2; simp at h2
    | cons i l => exact ⟨i,l,rfl⟩
  rw [he] at h3 h4
  simp only [List.tail_cons,List.all_eq_true,Bool.not_eq_true'] at h4
  have ht : g.tail = img.map (· >>> 1) := by rw [tail,he]; rfl
  have hs : substW (s.x :: s.us.map Subtype.val) g.img = PC.word (s.x :: s.us.map Subtype.val) i0 ::
      (substW s.us g.tail).map Subtype.val := by
    rw [he,ht,substW,List.map_cons,substW,List.map_map,List.map_map]
    congr 1
    refine List.map_congr_left fun n hn => ?_
    rw [PC.word,h4 n hn,ite_eq_right (by decide)]
    exact word_map a.ker.subtype s.us _
  rw [hs] at hp
  let s' : Site a r rs := ⟨_,_,by
    rw [Site.char_word _ s.hx]; exact ite_eq_left (by simpa using h3),hp⟩
  obtain ⟨σ,h,hσ⟩ := s.link s'
  refine ⟨σ,h,fun n => ?_,?_⟩
  · have h8 : (s.x :: s.us.map Subtype.val).map σ.toMonoidHom = substW (s.x :: s.us.map Subtype.val) g.img := by
      rw [hs,List.map_cons,List.map_map]
      have e1 : σ s.x = s'.x := congrArg Site.x hσ
      have e2 : s.us.map (Base.kerEquiv σ h) = s'.us := congrArg Site.us hσ
      refine List.cons_eq_cons.mpr ⟨e1,?_⟩
      change _ = s'.us.map Subtype.val
      rw [← e2,List.map_map]; rfl
    rw [← h8]; exact (word_map σ.toMonoidHom _ n).symm
  · have e2 : (s.push σ h).us = substW s.us g.tail := congrArg Site.us hσ
    have hq : Presents rs (substW s.us g.tail) := s'.inner
    rw [e2]
    have hl : bs.length = (g.cs.map (applyBits bs)).length := by
      simp only [fitsWord,Bool.and_eq_true,decide_eq_true_eq] at h6
      rw [List.length_map,h7,h6.1.1]
    have hz : ∀ q ∈ bs.zip (g.cs.map (applyBits bs)), PairModel rs s.us (substW s.us g.tail) q.1 q.2 := by
      intro q hq'
      refine packedCheck_models s.inner hq hb.1 h5 q hq' ?_
      obtain ⟨k,hk,hk'⟩ := List.mem_iff_getElem.mp (List.of_mem_zip hq').1
      rw [← hk',← applyBits_pow bs k hk]; exact B.normal _
    have h0 : PairModel rs s.us (substW s.us g.tail) 0 0 := by
      have : ∃ q, q ∈ bs.zip (g.cs.map (applyBits bs)) := by
        refine List.exists_mem_of_length_pos ?_
        rw [List.length_zip,← hl]; omega
      obtain ⟨q,hq'⟩ := this
      exact pairModel_zero s.inner hq hb.1 (hz q hq')
    intro n
    have := pair_sum s.inner hq hb.1 bs _ hl h0 hz n
    rwa [← applyBits_map (applyBits bs) (applyBits_zero' _) (applyBits_xor' _)] at this

end Gen

/-- Bahn einer normalen Maske, `none` ohne Wachstum. -/
def labN (m : ℕ) (gs : List Word) (n : ℕ) : Option (Orbits m gs) :=
  if n.testBit m then some (Quot.mk _ ⟨n % 2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩) else none

def lab (pv : List ℕ) (m : ℕ) (gs : List Word) (b : ℕ) : Option (Orbits m gs) := labN m gs (gather pv b)

section labels

variable {bs pv : List ℕ} {m : ℕ} {gs : List Word}

theorem split_top {n m : ℕ} (hn : n < 2^(m+1)) (h : n.testBit m = true) : n = n % 2^m ^^^ 2^m := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [Nat.testBit_xor,Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
  rcases lt_trichotomy k m with hk | rfl | hk
  · rw [decide_eq_true hk,decide_eq_false (by omega),Bool.xor_false,Bool.true_and]
  · simp [h]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hk)),decide_eq_false (by omega),decide_eq_false (by omega)]; rfl

theorem top_bit {n m : ℕ} (hn : n < 2^m) : (n ^^^ 2^m).testBit m = true ∧ (n ^^^ 2^m) % 2^m = n := by
  constructor
  · rw [Nat.testBit_xor,Nat.testBit_lt_two_pow hn,Nat.testBit_two_pow]; simp
  · rw [Nat.xor_mod_two_pow,Nat.mod_self,Nat.xor_zero,Nat.mod_eq_of_lt hn]

theorem applyBits_low (cs : List ℕ) (m : ℕ) (h : ∀ c ∈ cs.take m, c < 2^m) (n : ℕ) (hn : n < 2^m) : applyBits cs n < 2^m := by
  suffices ∀ (cs : List ℕ) (k n : ℕ), (∀ c ∈ cs.take k, c < 2^m) → n < 2^k → applyBits cs n < 2^m from this cs m n h hn
  intro cs
  induction cs with
  | nil => intro k n _ _; exact Nat.two_pow_pos _
  | cons c cs ih =>
    intro k n h hn
    cases k with
    | zero => rw [show n = 0 by simpa using hn,applyBits_zero']; exact Nat.two_pow_pos _
    | succ k =>
      rw [List.take_succ_cons,List.forall_mem_cons] at h
      have h1 := ih k (n>>>1) h.2 (by rw [Nat.shiftRight_eq_div_pow]; rw [pow_succ] at hn; omega)
      rw [applyBits]
      split
      · exact Nat.xor_lt_two_pow h.1 h1
      · rwa [Nat.zero_xor]

theorem Gen.lab_eq {g : Gen} (hg : g.ok r rs bs m = true) (B : Basis rs bs pv) (hm : g.word = [] ∨ g.word ∈ gs)
    (n : ℕ) (hn : n < 2^(m+1)) : lab pv m gs (applyBits bs n) = lab pv m gs (applyBits bs (applyBits g.cs n)) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨_,h6⟩,h7⟩,h8⟩,_⟩ := hg
  have hlow := applyBits_low g.cs m h8
  have hhi (x : ℕ) (hx : x < 2^m) := fitsWord_sound h6 x hx
  have hact (x : Fin (2^m)) : tilts m g.word x.val < 2^m := by rw [← act_val]; exact (act m g.word x).isLt
  have pe : 2^m < 2^(m+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  cases ht : n.testBit m with
  | true =>
    have he := split_top hn ht
    have hl : n % 2^m < 2^m := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h9 := hhi _ hl
    rw [← he] at h9
    have hb : applyBits g.cs n < 2^bs.length := by
      rw [h9,h7]; exact Nat.xor_lt_two_pow (lt_trans (hact ⟨_,hl⟩) pe) pe
    have hc := top_bit (hact ⟨_,hl⟩)
    unfold lab
    rw [B.gather_apply n (by rw [h7]; exact hn),B.gather_apply _ hb,h9]
    unfold labN
    rw [ite_eq_left ht,ite_eq_left hc.1]
    congr 1
    have e : (⟨(tilts m g.word (n%2^m) ^^^ 2^m) % 2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^m)) = act m g.word ⟨n%2^m,hl⟩ :=
      Fin.ext (hc.2.trans (act_val m g.word ⟨n%2^m,hl⟩).symm)
    refine Eq.trans ?_ (congrArg _ e).symm
    rcases hm with h | h
    · rw [h]; rfl
    · exact Quot.sound ⟨g.word,h,rfl⟩
  | false =>
    have hl : n < 2^m := by
      by_contra hc
      rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp hc) hn] at ht; cases ht
    have h9 := hlow n hl
    unfold lab
    rw [B.gather_apply n (by rw [h7]; exact hn),B.gather_apply _ (by rw [h7]; exact lt_trans h9 pe)]
    unfold labN
    rw [ht,Nat.testBit_lt_two_pow h9]; rfl

end labels

/-! ### Invarianz der Bahn -/

variable (pv : List ℕ) (m : ℕ) (gs : List Word)

/-- Der Automorphismus σ ändert die Bahn der Maske nicht. -/
def Good (s : Site a r rs) (σ : MulAut Q) : Prop := ∃ h : ∀ q, a.c (σ q) = a.c q,
  ∀ (j : a.ker → a.ker → F) (l : Law a.ker j) (b b' : ℕ), b ∈ normalBits rs → b' ∈ normalBits rs →
    Tag l rs s.us b → Tag l rs (s.push σ h).us b' → lab pv m gs b = lab pv m gs b'

variable {pv m gs}

theorem Law.pull {H K : Type} [Group H] [Group K] {j : K → K → F} (l : Law K j) (σ : H ≃* K) : Law H fun x y => j (σ x) (σ y) := by
  refine ⟨fun x => (congrArg (j · (σ x)) (map_one σ)).trans (l.1 _),fun x => (congrArg (j (σ x)) (map_one σ)).trans (l.2.1 _),fun x y z => ?_⟩
  change j (σ x) (σ y) + j (σ (x*y)) (σ z) = j (σ y) (σ z) + j (σ x) (σ (y*z))
  rw [map_mul,map_mul]; exact l.2.2 _ _ _

theorem Tag.push {H K : Type} [Group H] [Group K] {j : K → K → F} {l : Law K j} (σ : H ≃* K) {xs : List H} {b : ℕ}
    (h : Tag (l.pull σ) rs xs b) : Tag l rs (xs.map σ) b :=
  h.move σ (fun _ => 0) fun x y => by ring

theorem Tag.pull {H K : Type} [Group H] [Group K] {j : K → K → F} {l : Law K j} (σ : H ≃* K) {xs : List H} {b : ℕ}
    (h : Tag l rs (xs.map σ) b) : Tag (l.pull σ) rs xs b := by
  have := h.move (l' := l.pull σ) σ.symm (fun _ => 0) fun x y => by
    rw [σ.apply_symm_apply,σ.apply_symm_apply]; ring
  rwa [List.map_map,show σ.symm ∘ σ = id from funext σ.symm_apply_apply,List.map_id] at this

namespace Good

theorem one (hb : Bounded (r::rs)) (s : Site a r rs) : Good pv m gs s 1 := by
  refine ⟨fun _ => rfl,fun j l b b' hn hn' h h' => ?_⟩
  have e : (s.push (1 : MulAut Q) (a' := a) fun _ => rfl).us = s.us := by
    change s.us.map _ = s.us
    exact (List.map_congr_left fun x _ => rfl).trans (List.map_id _)
  rw [e] at h'
  rw [h.unique hb.1 h' hn hn']

theorem mul (hb : Bounded (r::rs)) {s : Site a r rs} {σ τ : MulAut Q} (h1 : Good pv m gs s σ) (h2 : Good pv m gs s τ) :
    Good pv m gs s (σ*τ) := by
  obtain ⟨p1,h1⟩ := h1
  obtain ⟨p2,h2⟩ := h2
  refine ⟨fun q => (p1 _).trans (p2 q),fun j l b b' hn hn' h h' => ?_⟩
  obtain ⟨c,hc,hc'⟩ := Tag.exist l (s.push σ p1).inner hb.1
  refine (h1 j l b c hn hc h hc').trans ?_
  refine h2 _ (l.pull (Base.kerEquiv σ p1)) c b' hc hn' (Tag.pull (l := l) _ hc') (Tag.pull (l := l) _ ?_)
  have e : (s.push τ p2).us.map (Base.kerEquiv σ p1) = (s.push (σ*τ) fun q => (p1 _).trans (p2 q)).us := by
    change (s.us.map _).map _ = s.us.map _
    rw [List.map_map]; rfl
  rw [e]; exact h'

theorem inv (hb : Bounded (r::rs)) {s : Site a r rs} {σ : MulAut Q} (h1 : Good pv m gs s σ) : Good pv m gs s σ⁻¹ := by
  obtain ⟨p1,h1⟩ := h1
  have p2 : ∀ q, a.c (σ⁻¹ q) = a.c q := fun q => by
    have := p1 (σ⁻¹ q); rw [MulAut.apply_inv_self] at this; exact this.symm
  refine ⟨p2,fun j l b b' hn hn' h h' => ?_⟩
  refine (h1 _ (l.pull (Base.kerEquiv σ⁻¹ p2)) b' b hn' hn (Tag.pull (l := l) _ h') (Tag.pull (l := l) _ ?_)).symm
  have e : (s.push σ p1).us.map (Base.kerEquiv σ⁻¹ p2) = s.us := by
    change (s.us.map _).map _ = s.us
    rw [List.map_map]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    exact Subtype.ext (MulAut.inv_apply_self Q σ x.val)
  rw [e]; exact h

theorem gen {bs : List ℕ} {g : Gen} (hg : g.ok r rs bs m = true) (hb : Bounded (r::rs)) (B : Basis rs bs pv) (hm : g.word = [] ∨ g.word ∈ gs)
    (s : Site a r rs) : ∃ σ : MulAut Q, Good pv m gs s σ ∧ ∀ n, σ (word (s.x :: s.us.map Subtype.val) n) =
      word (substW (s.x :: s.us.map Subtype.val) g.img) n := by
  obtain ⟨σ,h,h1,h2⟩ := g.move hg hb B s
  refine ⟨σ,⟨h,fun j l b b' hn hn' ht ht' => ?_⟩,h1⟩
  have hl : bs.length = m+1 := by
    simp only [Gen.ok,Bool.and_eq_true,decide_eq_true_eq] at hg; exact hg.1.1.2
  have h3 := B.apply_gather b hn
  have h4 := h2 (gather pv b)
  rw [h3] at h4
  have h5 := (ht.change h4).unique hb.1 ht' (B.normal _) hn'
  rw [← h5]
  conv_lhs => rw [← h3]
  exact Gen.lab_eq hg B hm _ (by rw [← hl,B.len]; exact gather_lt _ _)

end Good

/-- Verwandte Daten haben dieselbe Bahn. -/
theorem lab_related {j : Q → Q → F} {j' : Q' → Q' → F} (l : a.Law j) (l' : a'.Law j') (s : Site a r rs) (s' : Site a' r rs)
    (full : ∀ (σ : MulAut Q'), (∀ q, a'.c (σ q) = a'.c q) → Good pv m gs s' σ) {b b' : ℕ}
    (hn : b ∈ normalBits rs) (hn' : b' ∈ normalBits rs) (h : Tag l.restr rs s.us b) (h' : Tag l'.restr rs s'.us b')
    (hr : Base.Related a a' j j') : lab pv m gs b = lab pv m gs b' := by
  obtain ⟨P,f,hP,_,hf⟩ := hr
  have h1 : Tag l'.restr rs (s.push P hP).us b :=
    h.move (Base.kerEquiv P hP) (fun q => f q) fun x y => hf x y x.property y.property
  obtain ⟨σ,hσ,e⟩ := s'.link (s.push P hP)
  obtain ⟨_,h2⟩ := full σ hσ
  refine (h2 _ l'.restr b' b hn' hn h' ?_).symm
  rw [e]; exact h1

theorem related_tag {j : Q → Q → F} {j' : Q' → Q' → F} (l : a.Law j) (l' : a'.Law j') (s : Site a r rs) (s' : Site a' r rs) {b : ℕ}
    (h : Tag l.restr rs s.us b) (h' : Tag l'.restr rs s'.us b) : Base.Related a a' j j' := by
  obtain ⟨P,hP,e⟩ := s.link s'
  have e1 : s'.us = s.us.map (Base.kerEquiv P hP) := (congrArg Site.us e).symm
  rw [e1] at h'
  obtain ⟨f,f1,hf⟩ := h.same (Tag.pull (l := l'.restr) _ h')
  classical
  let g (q : Q) : F := if hq : q ∈ a.ker then f ⟨q,hq⟩ else 0
  have hg {q : Q} (hq : q ∈ a.ker) : g q = f ⟨q,hq⟩ := dite_eq_left hq
  refine ⟨P,g,hP,(hg a.ker.one_mem).trans f1,fun x y hx hy => ?_⟩
  have hx' : x ∈ a.ker := hx
  have hy' : y ∈ a.ker := hy
  rw [hg hx',hg hy',hg (mul_mem hx' hy')]
  exact hf ⟨x,hx⟩ ⟨y,hy⟩

/-- Gleiche Bahn: verwandt. -/
theorem related_lab {bs : List ℕ} {gens : List Gen} (hg : ∀ g ∈ gens, g.ok r rs bs m = true) (hb : Bounded (r::rs)) (B : Basis rs bs pv)
    (hw : ∀ w ∈ gs, ∃ g ∈ gens, g.word = w) (hl : bs.length = m+1) {j : Q → Q → F} {j' : Q' → Q' → F} (l : a.Law j) (l' : a'.Law j')
    (s : Site a r rs) (s' : Site a' r rs) {b b' : ℕ} (hn : b ∈ normalBits rs) (hn' : b' ∈ normalBits rs)
    (h : Tag l.restr rs s.us b) (h' : Tag l'.restr rs s'.us b') (he : lab pv m gs b = lab pv m gs b') (h0 : lab pv m gs b ≠ none) :
    Base.Related a a' j j' := by
  have ex (b) (hn : b ∈ normalBits rs) (h0 : lab pv m gs b ≠ none) : ∃ x : Fin (2^m), b = applyBits bs (x.val ^^^ 2^m) ∧ lab pv m gs b = some (Quot.mk _ x) := by
    unfold lab labN at h0 ⊢
    split at h0
    · rename_i ht
      refine ⟨⟨gather pv b % 2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,?_,by rw [ite_eq_left ht]⟩
      rw [← split_top (by rw [← hl,B.len]; exact gather_lt _ _) ht,B.apply_gather b hn]
    · exact (h0 rfl).elim
  obtain ⟨x,hx,hx'⟩ := ex b hn h0
  obtain ⟨y,hy,hy'⟩ := ex b' hn' (he ▸ h0)
  rw [hx',hy'] at he
  have hq := Quot.eqvGen_exact (Option.some.inj he)
  let S (x : Fin (2^m)) : Prop := ∃ s : Site a r rs, Tag l.restr rs s.us (applyBits bs (x.val ^^^ 2^m))
  have fits (g : Gen) (h : g.ok r rs bs m = true) (x : Fin (2^m)) : applyBits g.cs (x.val ^^^ 2^m) = (act m g.word x).val ^^^ 2^m := by
    simp only [Gen.ok,Bool.and_eq_true] at h
    rw [act_val]; exact fitsWord_sound h.1.1.1.2 _ x.isLt
  have step (x y : Fin (2^m)) (he : edge m gs x y) : S x ↔ S y := by
    obtain ⟨w,hw',rfl⟩ := he
    obtain ⟨g,hg',rfl⟩ := hw w hw'
    have hk := hg g hg'
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨σ,h1,h2,h3⟩ := g.move hk hb B t
      refine ⟨t.push σ h1,?_⟩
      rw [← fits g hk]; exact ht.change (h3 _)
    · rintro ⟨t,ht⟩
      obtain ⟨σ,h1,h2,_⟩ := g.move hk hb B t
      have p2 : ∀ q, a.c (σ.symm q) = a.c q := fun q => by
        have := h1 (σ.symm q); rw [σ.apply_symm_apply] at this; exact this.symm
      let t' := t.push σ.symm p2
      obtain ⟨τ,k1,k2,k3⟩ := g.move hk hb B t'
      have e : (t'.push τ k1).us = t.us := by
        have hτ : ∀ q, τ (σ.symm q) = q := by
          intro q
          obtain ⟨n,hn⟩ := t.pres.exists_word_eq (σ.symm q)
          have a1 := h2 n
          rw [hn,σ.apply_symm_apply] at a1
          obtain ⟨n',hn'⟩ := t.pres.exists_word_eq q
          have a2 := k2 n'
          have a3 : t'.x :: t'.us.map Subtype.val = (t.x :: t.us.map Subtype.val).map σ.symm.toMonoidHom := by
            rw [List.map_cons]
            refine List.cons_eq_cons.mpr ⟨rfl,?_⟩
            change (t.us.map _).map _ = _
            rw [List.map_map,List.map_map]; rfl
          have a5 : substW ((t.x :: t.us.map Subtype.val).map σ.symm.toMonoidHom) g.img =
              (substW (t.x :: t.us.map Subtype.val) g.img).map σ.symm.toMonoidHom := by
            unfold substW; rw [List.map_map]
            exact List.map_congr_left fun n _ => word_map σ.symm.toMonoidHom _ n
          rw [a3,a5,word_map,word_map,hn'] at a2
          refine a2.trans ?_
          have a4 := h2 n'
          rw [hn'] at a4
          rw [← a4]; exact σ.symm_apply_apply q
        change (t.us.map _).map _ = _
        rw [List.map_map]
        exact (List.map_congr_left fun x _ => Subtype.ext (hτ x.val)).trans (List.map_id _)
      refine ⟨t',?_⟩
      have := pair_symm (k3 (x.val ^^^ 2^m))
      rw [e,fits g hk] at this
      exact ht.change this
  have hS : S y := by
    have h1 : S x := ⟨s,by rw [← hx]; exact h⟩
    have : ∀ x y, Relation.EqvGen (edge m gs) x y → (S x ↔ S y) := by
      intro x y he
      induction he with
      | rel x y h => exact step x y h
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ h1 h2 => exact h1.trans h2
    exact (this x y hq).mp h1
  obtain ⟨t,ht⟩ := hS
  rw [← hy] at ht
  exact related_tag l l' t s' ht h'

end Gruppen2048.Chain.Two
