module

public import Gruppen2048.PcExtend

/-!
# Bitkodierung der zentralen Erweiterungen

Die Eingabe wird ab dem niedrigsten Bit zeilenweise gelesen. Jede Zeile
beginnt mit dem Quadratbit, danach folgen die Bits der Konjugationsbilder
in der Reihenfolge der Liste. Für die neu angehängten Relationen werden
keine Bits verbraucht. Kodierung und Dekodierung durchlaufen die Zeilen
direkt und brauchen keine Liste möglicher Erweiterungen.
-/

@[expose] public section

namespace Gruppen2048.PC

namespace Extension

def putWord (n a bits : ℕ) : ℕ := if bits.testBit 0 then a + 2 ^ n else a

def putImages (n : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => [2 ^ n]
  | a :: as, bits => putWord n a bits :: putImages n as (bits >>> 1)

def putRow (n : ℕ) (r : Row) (bits : ℕ) : Row :=
  ⟨putWord n r.sq bits, putImages n r.images (bits >>> 1)⟩

def getWord (a b rest : ℕ) : ℕ := if b = a then 2 * rest else 2 * rest + 1

def getImages : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, rest => getWord a b (getImages as bs rest)
  | _, _, rest => rest

def getRow (r s : Row) (rest : ℕ) : ℕ :=
  getWord r.sq s.sq (getImages r.images s.images rest)

theorem putWord_ok (n a bits : ℕ) : LiftWord n a (putWord n a bits) := by
  unfold putWord LiftWord
  split <;> simp

theorem putImages_ok (n : ℕ) (as : List ℕ) (bits : ℕ) :
    ∃ bs, putImages n as bits = bs ++ [2 ^ n] ∧ List.Forall₂ (LiftWord n) as bs := by
  induction as generalizing bits with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons a as ih =>
    obtain ⟨bs, he, hb⟩ := ih (bits >>> 1)
    exact ⟨_ :: bs, by rw [putImages, he, List.cons_append], .cons (putWord_ok _ _ _) hb⟩

theorem putRow_ok (n : ℕ) (r : Row) (bits : ℕ) :
    LiftRow n r (putRow n r bits) :=
  ⟨putWord_ok _ _ _, putImages_ok _ _ _⟩

theorem get_putWord (n a bits : ℕ) :
    getWord a (putWord n a bits) (bits >>> 1) = bits := by
  have hp := Nat.two_pow_pos n
  rw [getWord, putWord, Nat.testBit_zero, Nat.shiftRight_eq_div_pow, pow_one]
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

theorem get_putImages (n : ℕ) (as : List ℕ) (bits : ℕ) :
    getImages as (putImages n as bits) (bits >>> as.length) = bits := by
  induction as generalizing bits with
  | nil => simp [getImages]
  | cons a as ih =>
    rw [putImages, getImages, List.length_cons, Nat.add_comm as.length, Nat.shiftRight_add,
      ih, get_putWord]

theorem get_putRow (n : ℕ) (r : Row) (bits : ℕ) :
    getRow r (putRow n r bits) (bits >>> (r.images.length + 1)) = bits := by
  dsimp only [getRow, putRow]
  rw [Nat.add_comm r.images.length, Nat.shiftRight_add, get_putImages, get_putWord]

theorem put_getWord {n a b : ℕ} (h : LiftWord n a b) (rest : ℕ) :
    putWord n a (getWord a b rest) = b ∧ getWord a b rest >>> 1 = rest := by
  have hp := Nat.two_pow_pos n
  rw [putWord, Nat.testBit_zero, Nat.shiftRight_eq_div_pow, pow_one, getWord]
  simp only [decide_eq_true_eq]
  rcases h with rfl | rfl <;> split_ifs <;> omega

theorem put_getImages {n : ℕ} {as bs : List ℕ} (h : List.Forall₂ (LiftWord n) as bs)
    (rest : ℕ) :
    let bits := getImages as (bs ++ [2 ^ n]) rest
    putImages n as bits = bs ++ [2 ^ n] ∧ bits >>> as.length = rest := by
  induction h with
  | nil => simp [putImages, getImages]
  | @cons a b as bs hab _ ih =>
    dsimp only [List.cons_append, getImages, List.length_cons]
    rw [putImages, Nat.add_comm as.length, Nat.shiftRight_add, (put_getWord hab _).1,
      (put_getWord hab _).2, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

theorem put_getRow {n : ℕ} {r s : Row} (h : LiftRow n r s) (rest : ℕ) :
    putRow n r (getRow r s rest) = s ∧ getRow r s rest >>> (r.images.length + 1) = rest := by
  obtain ⟨h0, bs, he, hb⟩ := h
  obtain ⟨hs, ht⟩ := put_getImages hb rest
  unfold putRow getRow
  rw [Nat.add_comm r.images.length, Nat.shiftRight_add, (put_getWord h0 _).1,
    (put_getWord h0 _).2, he, hs, ht, ← he]
  exact ⟨rfl, rfl⟩

end Extension

open Extension

/-- Wahl aller Relationsbits für eine zentrale Erweiterung. -/
def liftCode : Code → ℕ → Code
  | [], _ => [⟨0, []⟩]
  | r :: rs, bits =>
    putRow rs.length r bits :: liftCode rs (bits >>> (r.images.length + 1))

/-- Rückgewinnung der Bits aus einem angehobenen Code. -/
def liftBits : Code → Code → ℕ
  | r :: rs, s :: ss => getRow r s (liftBits rs ss)
  | _, _ => 0

def liftSize : Code → ℕ
  | [] => 0
  | r :: rs => liftSize rs + (r.images.length + 1)

variable {rs ss : Code}

theorem liftCode_ok (rs : Code) (bits : ℕ) : LiftOf rs (liftCode rs bits) := by
  induction rs generalizing bits with
  | nil => exact .nil
  | cons r rs ih => exact .cons (ih _) (putRow_ok _ _ _)

theorem liftCode_bounded (hb : Bounded rs) (bits : ℕ) : Bounded (liftCode rs bits) :=
  (liftCode_ok rs bits).bounded hb

theorem liftSize_eq (hb : Bounded rs) :
    liftSize rs = rs.length * (rs.length + 1) / 2 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [liftSize, ih hb.1, hb.2.1, List.length_cons]
    have he (n : ℕ) : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [he]
    omega

private theorem next_lt (r : Row) (rs : Code) (b : ℕ) :
    b < 2 ^ liftSize (r :: rs) ↔ b >>> (r.images.length + 1) < 2 ^ liftSize rs := by
  rw [liftSize, pow_add, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]

theorem liftBits_liftCode (rs : Code) (bits : ℕ) (hb : bits < 2 ^ liftSize rs) :
    liftBits rs (liftCode rs bits) = bits := by
  induction rs generalizing bits with
  | nil => simp [liftBits, liftSize] at hb ⊢; omega
  | cons r rs ih =>
    rw [liftCode, liftBits, ih _ ((next_lt _ _ _).mp hb), get_putRow]

theorem LiftOf.decode (h : LiftOf rs ss) :
    liftCode rs (liftBits rs ss) = ss ∧ liftBits rs ss < 2 ^ liftSize rs := by
  induction h with
  | nil => exact ⟨rfl, by decide⟩
  | @cons r s rs ss _ hr ih =>
    rw [liftBits, liftCode, next_lt, (put_getRow hr _).1, (put_getRow hr _).2, ih.1]
    exact ⟨rfl, ih.2⟩

def liftCodeEquiv (rs : Code) (hb : Bounded rs) :
    Fin (2 ^ (rs.length * (rs.length + 1) / 2)) ≃ {ss : Code // LiftOf rs ss} where
  toFun b := ⟨liftCode rs b.val, liftCode_ok _ _⟩
  invFun s := ⟨liftBits rs s.val, by rw [← liftSize_eq hb]; exact s.property.decode.2⟩
  left_inv b := Fin.ext (liftBits_liftCode _ _ (by rw [liftSize_eq hb]; exact b.isLt))
  right_inv s := Subtype.ext s.property.decode.1

theorem liftOf_card (rs : Code) (hb : Bounded rs) :
    Nat.card {ss : Code // LiftOf rs ss} = 2 ^ (rs.length * (rs.length + 1) / 2) := by
  rw [← Nat.card_congr (liftCodeEquiv rs hb), Nat.card_fin]

theorem liftOf_iff : LiftOf rs ss ↔ liftCode rs (liftBits rs ss) = ss := by
  refine ⟨fun h => h.decode.1, fun h => ?_⟩
  exact h ▸ liftCode_ok rs (liftBits rs ss)

instance (rs ss : Code) : Decidable (LiftOf rs ss) :=
  decidable_of_iff _ liftOf_iff.symm

@[simp] theorem liftCode_length (rs : Code) (bits : ℕ) :
    (liftCode rs bits).length = rs.length + 1 := (liftCode_ok rs bits).length

@[simp] theorem liftCodeEquiv_apply (rs : Code) (hb : Bounded rs)
    (b : Fin (2 ^ (rs.length * (rs.length + 1) / 2))) :
    (liftCodeEquiv rs hb b).val = liftCode rs b.val := rfl

variable {G H : Type} [Group G] [Group H] {xs : List H}

/-- Jede vorgegebene Wahl von Urbildern wird durch eine Bitfolge erfasst.
Welche Bitfolgen tatsächlich Gruppen darstellen, ist eine eigene Frage. -/
theorem Presents.extend_bits (hp : Presents rs xs) (hb : Bounded rs)
    (π : G →* H) (z : G) (hz : z ≠ 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z)
    (ys : List G) (hmap : ys.map π = xs) :
    ∃ b : Fin (2 ^ (rs.length * (rs.length + 1) / 2)),
      Presents (liftCode rs b.val) (ys ++ [z]) := by
  obtain ⟨ss, hl, _, he⟩ := hp.extend hb π z hz hc hk ys hmap
  refine ⟨(liftCodeEquiv rs hb).symm ⟨ss, hl⟩, ?_⟩
  change Presents (liftCode rs (liftBits rs ss)) _
  rw [hl.decode.1]
  exact he

theorem Presents.exists_extension_bits (hp : Presents rs xs) (hb : Bounded rs)
    (π : G →* H) (hπ : Function.Surjective π) (z : G) (hz : z ≠ 1)
    (hc : z ∈ Subgroup.center G) (hk : ∀ u : G, π u = 1 ↔ u = 1 ∨ u = z) :
    ∃ (ys : List G) (b : Fin (2 ^ (rs.length * (rs.length + 1) / 2))),
      ys.map π = xs ∧ Presents (liftCode rs b.val) (ys ++ [z]) := by
  obtain ⟨ys, _, hmap, _⟩ := hp.exists_extension hb π hπ z hz hc hk
  obtain ⟨b, he⟩ := hp.extend_bits hb π z hz hc hk ys hmap
  exact ⟨ys, b, hmap, he⟩

end Gruppen2048.PC
