module

public import Gruppen2048.PcSymbol
public import Gruppen2048.PcProject

/-!
# Änderung der Hebungen bei zentralen Erweiterungen

Wird die Hebung des i-ten Erzeugers um einen zentralen Faktor der Ordnung
zwei geändert, so wird jedes Wort, dessen i-tes Bit gesetzt ist, mit diesem
Faktor multipliziert. Auf den Relationsbits wirken diese Änderungen durch
Addition einer festen, linear von der Wahl der Änderungen abhängigen Maske.
-/

@[expose] public section

namespace Gruppen2048.PC

open Extension

/-- Korrektur der Bildbits. `u` zählt alle Änderungen der Hebungen im Rest
der Präsentation, `v` nur die noch nicht abgearbeiteten Erzeuger. -/
def deltaImages : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, rest => rest
  | a :: as, u, v, rest =>
    Nat.bit (parity (a &&& u) ^^ v.testBit 0) (deltaImages as u (v >>> 1) rest)

/-- Korrektur der Relationsbits in der Reihenfolge von `liftCode`. -/
def delta : Code → ℕ → ℕ
  | [], _ => 0
  | r :: rs, change =>
    let t := change >>> 1
    Nat.bit (parity (r.sq &&& t)) (deltaImages r.images t t (delta rs t))

private theorem shr_xor (u v n : ℕ) :
    (u ^^^ v) >>> n = (u >>> n) ^^^ (v >>> n) :=
  Nat.eq_of_testBit_eq fun _ => by simp only [Nat.testBit_shiftRight, Nat.testBit_xor]

private theorem shr_and (u v n : ℕ) :
    (u &&& v) >>> n = (u >>> n) &&& (v >>> n) :=
  Nat.eq_of_testBit_eq fun _ => by simp only [Nat.testBit_shiftRight, Nat.testBit_and]

private theorem shift_images (as : List ℕ) (u v t : ℕ) :
    deltaImages as u v t >>> as.length = t := by
  induction as generalizing v with
  | nil => simp [deltaImages]
  | cons a as ih =>
    rw [deltaImages, List.length_cons, Nat.add_comm as.length, Nat.shiftRight_add,
      shr_one_bit, ih]

theorem delta_tail (r : Row) (rs : Code) (change : ℕ) :
    delta (r :: rs) change >>> (r.images.length + 1) = delta rs (change >>> 1) := by
  rw [delta, Nat.add_comm r.images.length, Nat.shiftRight_add, shr_one_bit, shift_images]

theorem delta_lt (rs : Code) (change : ℕ) : delta rs change < 2 ^ liftSize rs := by
  induction rs generalizing change with
  | nil => simp [delta]
  | cons r rs ih =>
    rw [liftSize, pow_add, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← Nat.shiftRight_eq_div_pow, delta_tail]
    exact ih _

private theorem images_xor (as : List ℕ) (u v t u' v' t' : ℕ) :
    deltaImages as (u ^^^ u') (v ^^^ v') (t ^^^ t') =
      deltaImages as u v t ^^^ deltaImages as u' v' t' := by
  induction as generalizing v v' with
  | nil => rfl
  | cons a as ih =>
    rw [deltaImages, deltaImages, deltaImages, shr_xor, ih, Nat.and_xor_distrib_left,
      parity_xor, Nat.testBit_xor, Nat.xor_bit]
    exact congrArg (fun b => Nat.bit b _)
      ((show ∀ x y z w : Bool, (x ^^ y ^^ (z ^^ w)) = ((x ^^ z) != (y ^^ w))
        by decide) _ _ _ _)

/-- Die Korrektur ist linear, also genügt die Kenntnis der Einzeländerungen. -/
theorem delta_xor (rs : Code) (u v : ℕ) :
    delta rs (u ^^^ v) = delta rs u ^^^ delta rs v := by
  induction rs generalizing u v with
  | nil => simp [delta]
  | cons r rs ih =>
    simp only [delta, shr_xor, ih, images_xor, Nat.and_xor_distrib_left, parity_xor,
      Nat.xor_bit]

@[simp] theorem delta_zero (rs : Code) : delta rs 0 = 0 := by
  simpa only [Nat.xor_self] using delta_xor rs 0 0

variable {G : Type} [Group G] {z : G} {rs : Code} {bits : ℕ} {ys : List G}

/-- Multiplikation der ausgewählten Hebungen mit z. -/
def modify : List G → G → ℕ → List G
  | [], _, _ => []
  | x :: xs, z, change => z ^ (change.testBit 0).toNat * x :: modify xs z (change >>> 1)

@[simp] theorem modify_length (ys : List G) (z : G) (change : ℕ) :
    (modify ys z change).length = ys.length := by
  induction ys generalizing change <;> simp [modify, *]

private theorem pow_xor (hz : z ^ 2 = 1) (b c : Bool) :
    z ^ (b ^^ c).toNat = z ^ b.toNat * z ^ c.toNat := by
  cases b <;> cases c <;> simp [← sq, hz]

private theorem comm (hc : z ∈ Subgroup.center G) (x : G) (i : ℕ) :
    Commute x (z ^ i) :=
  Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc i) x

theorem word_modify (ys : List G) (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1)
    (change a : ℕ) (ha : a < 2 ^ ys.length) :
    word (modify ys z change) a = z ^ (parity (a &&& change)).toNat * word ys a := by
  induction ys generalizing a change with
  | nil =>
    have : a = 0 := by simpa using ha
    simp [modify, word, this]
  | cons x ys ih =>
    rw [modify, word, word, ih _ _ (shr_one_lt ha), parity_step (a &&& change),
      Nat.testBit_and, shr_and, pow_xor hz]
    cases a.testBit 0 with
    | false => simp
    | true =>
      simp only [ite_true, Bool.true_and]
      rw [mul_assoc, (comm hc (word ys (a >>> 1)) _).left_comm, mul_assoc,
        (comm hc (z ^ _) _).left_comm]

private theorem word_put (ys : List G) (z : G) (n a bits : ℕ) (hl : ys.length = n)
    (ha : a < 2 ^ n) :
    word (ys ++ [z]) (putWord n a bits) = z ^ (bits.testBit 0).toNat * word ys a := by
  subst n
  obtain ⟨hl, hh⟩ := append_word ys z a ha
  cases h : bits.testBit 0 <;> simp [putWord, h, hl, hh]

private theorem word_put_changed (ys : List G) (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1)
    (n a change bits bits' : ℕ) (c : Bool) (hl : ys.length = n)
    (ha : a < 2 ^ n)
    (he : bits'.testBit 0 = (bits.testBit 0 ^^ (parity (a &&& change) ^^ c))) :
    word (modify ys z change ++ [z]) (putWord n a bits') =
      z ^ c.toNat * word (ys ++ [z]) (putWord n a bits) := by
  rw [word_put _ _ _ _ _ ((modify_length ..).trans hl) ha,
    word_put _ _ _ _ _ hl ha, word_modify ys hc hz _ _ (by rwa [hl]),
    ← mul_assoc, ← mul_assoc, ← pow_xor hz, ← pow_xor hz, he,
    (show ∀ x y b : Bool, (x ^^ (y ^^ b) ^^ y) = (b ^^ x) by decide)]

private theorem conj_eq (hc : z ∈ Subgroup.center G) (i : ℕ) (x u : G) :
    z ^ i * x * u * (z ^ i * x)⁻¹ = x * u * x⁻¹ := by
  rw [mul_inv_rev, mul_assoc (z ^ i) x, mul_assoc (z ^ i) (x * u),
    ← mul_assoc (x * u), (comm hc (x * u * x⁻¹) i).symm.left_comm,
    mul_inv_cancel, mul_one]

private theorem conj_images (ys : List G) (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1)
    (n : ℕ) (hl : ys.length = n) (x : G) (us : List G) (as : List ℕ)
    (u v bits t : ℕ) (ha : ∀ a ∈ as, a < 2 ^ n) (hs : us.length = as.length)
    (h : (us ++ [z]).map (fun y => x * y * x⁻¹) =
      (putImages n as bits).map (word (ys ++ [z]))) :
    (modify us z v ++ [z]).map (fun y => x * y * x⁻¹) =
      (putImages n as (bits ^^^ deltaImages as u v t)).map (word (modify ys z u ++ [z])) := by
  induction as generalizing bits v us with
  | nil =>
    have hu : us = [] := by simpa using hs
    subst us
    have hh := append_last (modify ys z u) z
    rw [modify_length, hl] at hh
    simp only [putImages, List.map_cons, List.map_nil, ← hl, append_last] at h
    simpa only [modify, putImages, List.map_cons, List.map_nil, hh] using h
  | cons a as ih =>
    cases us with
    | nil => simp at hs
    | cons y us =>
      simp only [List.length_cons, Nat.succ.injEq] at hs
      rw [List.forall_mem_cons] at ha
      simp only [List.cons_append, List.map_cons, putImages, List.cons.injEq] at h
      rw [modify, List.cons_append, List.map_cons, putImages, List.map_cons, deltaImages,
        shr_xor, shr_one_bit, ih us (v >>> 1) (bits >>> 1) ha.2 hs h.2,
        word_put_changed _ hc hz n a u bits _ (v.testBit 0) hl ha.1
          (by rw [Nat.testBit_xor, testBit_zero_of_bit]),
        (comm hc x _).left_comm, mul_assoc, h.1]

/-- Die Quadrat- und Konjugationsrelationen bleiben nach gleichzeitiger
Korrektur der Hebungen und der Relationsbits gültig. -/
theorem Relations.modify (hp : Relations (liftCode rs bits) (ys ++ [z]))
    (hb : Bounded rs) (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1) (change : ℕ) :
    Relations (liftCode rs (bits ^^^ delta rs change)) (PC.modify ys z change ++ [z]) := by
  have hl : ys.length = rs.length := by simpa using hp.length
  induction rs generalizing bits ys change with
  | nil =>
    have : ys = [] := by simpa using hl
    subst ys
    exact hp
  | cons r rs ih =>
    cases ys with
    | nil => simp at hl
    | cons x ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [liftCode, List.cons_append, Relations] at hp
      rw [liftCode, PC.modify, List.cons_append, Relations, shr_xor, delta_tail]
      refine ⟨ih hp.1 hb.1 _ hl, ?_, ?_⟩
      · have hz' : (z ^ (change.testBit 0).toNat) ^ 2 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
        rw [(comm hc x _).symm.mul_pow, hz', one_mul, hp.2.1]
        simpa only [putRow, Bool.toNat_false, pow_zero, one_mul] using
          (word_put_changed ys hc hz rs.length r.sq (change >>> 1) bits
            (bits ^^^ delta (r :: rs) change) false hl hb.2.2.1
            (by rw [Nat.testBit_xor, delta, testBit_zero_of_bit, Bool.xor_false])).symm
      · simp only [putRow, conj_eq hc, shr_xor, delta, shr_one_bit]
        exact conj_images ys hc hz rs.length hl x ys r.images _ _ _ _ hb.2.2.2
          (hl.trans hb.2.1.symm) hp.2.2

/-- Über jedem alten Normalwort werden weiterhin dieselben beiden Werte
erreicht. Das Ändern der Hebungen kann nur ihre Reihenfolge vertauschen. -/
private theorem word_surj (ys : List G) (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1)
    (change n : ℕ) (hn : n < 2 ^ (ys.length + 1)) :
    ∃ m < 2 ^ (ys.length + 1),
      word (modify ys z change ++ [z]) m = word (ys ++ [z]) n := by
  obtain ⟨a, ha, he⟩ := exists_low_word ys z n hn
  obtain ⟨h0, h1⟩ := append_word (modify ys z change) z a (by rwa [modify_length])
  rw [modify_length] at h1
  rw [word_modify ys hc hz _ _ ha] at h0 h1
  have ha0 : a < 2 ^ (ys.length + 1) := by rw [pow_succ]; omega
  have ha1 : a + 2 ^ ys.length < 2 ^ (ys.length + 1) := by rw [pow_succ]; omega
  cases h : parity (a &&& change) with
  | false =>
    simp only [h, Bool.toNat_false, pow_zero, one_mul] at h0 h1
    rcases he with he | he
    · exact ⟨_, ha0, h0.trans he.symm⟩
    · exact ⟨_, ha1, h1.trans he.symm⟩
  | true =>
    simp only [h, Bool.toNat_true, pow_one, ← mul_assoc, ← sq, hz, one_mul] at h0 h1
    rcases he with he | he
    · exact ⟨_, ha1, h1.trans he.symm⟩
    · exact ⟨_, ha0, h0.trans he.symm⟩

/-- Mit den korrigierten Relationsbits erhält man eine Präsentation derselben Gruppe. -/
theorem Presents.modify (hp : Presents (liftCode rs bits) (ys ++ [z]))
    (hb : Bounded rs) (hc : z ∈ Subgroup.center G) (hz : z ^ 2 = 1) (change : ℕ) :
    Presents (liftCode rs (bits ^^^ delta rs change)) (PC.modify ys z change ++ [z]) := by
  refine ⟨hp.rels.modify hb hc hz change, (Nat.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩⟩
  · intro g
    obtain ⟨n, rfl⟩ := hp.bij.2 g
    have hl : ys.length = rs.length := by simpa using hp.rels.length
    obtain ⟨m, hm, he⟩ := word_surj ys hc hz change n.val (by
      rw [hl, ← liftCode_length rs bits]
      exact n.isLt)
    exact ⟨⟨m, by rwa [liftCode_length, ← hl]⟩, he⟩
  · simpa only [liftCode_length] using Nat.card_congr (Equiv.ofBijective _ hp.bij)

end Gruppen2048.PC
