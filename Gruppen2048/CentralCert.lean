module

public import Gruppen2048.CentralBits

/-!
# Zertifikat für die Schranke eines Zentralisators

Für jeden Schritt der Stabilisatorkette genügen ein Vektor u, ein normiertes
Polynom p, ein Exponent m und die Zahl der zu verwendenden Potenzen von g.
Wir setzen t = p(g), s = t^m und r = ts. Das Zertifikat braucht weder eine
Primfaktorzerlegung noch eine Aussage über Ähnlichkeitsklassen.
-/

@[expose] public section

namespace Gruppen2048.Binary.CentralBits

variable {d : ℕ} {cols w : List ℕ} {g : BasisChange d}

structure Code where
  u : ℕ
  p : List Bool
  m : ℕ
  len : ℕ

namespace Code

variable (b : Code)

noncomputable def block (g : BasisChange d) : CentralBlock d where
  u := unpack d b.u
  r := poly g b.p * poly g b.p ^ b.m
  s := poly g b.p ^ b.m
  t := poly g b.p
  len := b.len

theorem commuting (g : BasisChange d) : (b.block g).Commuting g := by
  have hc := poly_central g b.p
  exact ⟨fun a ha => (hc a ha).mul_right ((hc a ha).pow_right _),
    fun a ha => (hc a ha).pow_right _, hc⟩

theorem comp_eq (g : BasisChange d) :
    (b.block g).r = (b.block g).s.comp (b.block g).t := by
  exact ((Commute.refl (poly g b.p)).pow_right b.m).eq

def S (cols : List ℕ) := (eval cols b.p)^[b.m]
def R (cols : List ℕ) (x : ℕ) := eval cols b.p (b.S cols x)

theorem s_eq (h : Encodes g cols) (x : ℕ) :
    unpack d (b.S cols x) = (b.block g).s (unpack d x) := by
  rw [S, iterate_eq (eval_eq h b.p)]
  exact (pow_apply_eq_iterate _ _ _).symm

theorem r_eq (h : Encodes g cols) (x : ℕ) :
    unpack d (b.R cols x) = (b.block g).r (unpack d x) := by
  rw [R, eval_eq h, b.s_eq h]
  rfl

theorem s_lt (h : Encodes g cols) (x : ℕ) (hx : x < 2 ^ d) : b.S cols x < 2 ^ d :=
  iterate_lt (eval_lt h b.p) b.m x hx

theorem r_lt (h : Encodes g cols) (x : ℕ) (hx : x < 2 ^ d) : b.R cols x < 2 ^ d :=
  eval_lt h b.p _ (b.s_lt h _ hx)

def images (d : ℕ) (cols w : List ℕ) : List ℕ :=
  (units d).map (b.R cols) ++ w.map (b.S cols)

theorem images_eq (h : Encodes g cols) (w : List ℕ) :
    span d (b.images d cols w) = (b.block g).imageSpace (span d w) := by
  rw [images, span_append, span_range (b.r_eq h), span_map (b.s_eq h),
    CentralBlock.imageSpace_eq, b.comp_eq g]

theorem images_lt (h : Encodes g cols) (hw : Bounded d w) :
    Bounded d (b.images d cols w) :=
  ((bound_units d).map (b.r_lt h)).append (hw.map (b.s_lt h))

def extend (cols w : List ℕ) : List ℕ :=
  w ++ (List.range b.len).map (fun i => (act cols)^[i] b.u)

theorem extend_eq (h : Encodes g cols) (w : List ℕ) :
    span d (b.extend cols w) = (b.block g).next g (span d w) := by
  have ha (x) : unpack d (act cols x) = g (unpack d x) := by rw [act_eq, h.apply]
  rw [extend, span_append, CentralBlock.next]
  congr 1
  unfold span CentralBlock.powers
  congr 1
  ext x
  simp only [Set.mem_ofPred, List.mem_map, List.mem_range, Set.mem_range, FunLike.coe_pow_eq_iterate]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, (iterate_eq ha i _).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i.val, i.isLt, rfl⟩, iterate_eq ha i.val _⟩

theorem extend_lt (h : Encodes g cols) (hw : Bounded d w) (hu : b.u < 2 ^ d) :
    Bounded d (b.extend cols w) := by
  have ha (x) (_ : x < 2 ^ d) : act cols x < 2 ^ d := by rw [act_eq]; exact applyBits_lt h.2.1 _
  refine hw.append ?_
  unfold Bounded
  rw [List.forall_mem_map]
  exact fun j _ => iterate_lt ha j _ hu

def valid (d : ℕ) (cols w : List ℕ) : Bool :=
  let I := b.images d cols w
  Nat.blt b.u (2 ^ d) && Nat.beq (b.R cols b.u) 0 &&
    Nat.blt (bitRank I) (bitRank (b.S cols b.u :: I))

def factor (d : ℕ) (cols w : List ℕ) : ℕ :=
  let I := b.images d cols w
  let U := d - bitRank ((units d).map (b.R cols))
  let L := d + bitRank I - bitRank ((units d).map (b.S cols)) -
    bitRank (I.map (eval cols b.p))
  2 ^ U - 2 ^ L

theorem valid_eq (h : Encodes g cols) (hw : Bounded d w) (hv : b.valid d cols w = true) :
    b.u < 2 ^ d ∧ (b.block g).r (b.block g).u = 0 ∧
      Module.finrank F ((b.block g).imageSpace (span d w)) <
        Module.finrank F ↥((b.block g).imageSpace (span d w) ⊔
          Submodule.span F {(b.block g).s (b.block g).u}) := by
  simp only [valid, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hv
  obtain ⟨⟨hu, hr⟩, hi⟩ := hv
  have hb := b.images_lt h hw
  rw [rank_eq hb, rank_eq (hb.cons (b.s_lt h _ hu)), span_cons, b.images_eq h, b.s_eq h] at hi
  refine ⟨hu, ?_, hi⟩
  change (b.block g).r (unpack d b.u) = 0
  rw [← b.r_eq h, hr, unpack_zero]

theorem factor_eq (h : Encodes g cols) (hw : Bounded d w) :
    b.factor d cols w = 2 ^ Module.finrank F (b.block g).upper -
      2 ^ Module.finrank F ((b.block g).lower (span d w)) := by
  have hb := b.images_lt h hw
  dsimp only [factor]
  rw [rank_eq ((bound_units d).map (b.r_lt h)), rank_eq ((bound_units d).map (b.s_lt h)),
    rank_eq hb, rank_eq (hb.map (eval_lt h b.p)), span_range (b.r_eq h),
    span_range (b.s_eq h), span_map (eval_eq h b.p), b.images_eq h, CentralBlock.upper_finrank,
    CentralBlock.lower_finrank_comp _ _ rfl]
  rfl

end Code

/-- Das laufende Produkt enthält von Anfang an das vorgegebene Gewicht. -/
def chain (d : ℕ) (cols : List ℕ) : List ℕ → ℕ → List Code → Bool
  | w, z, [] => Nat.beq (bitRank w) d && Nat.ble z (frames d d)
  | w, z, b :: bs => b.valid d cols w && chain d cols (b.extend cols w) (z * b.factor d cols w) bs

theorem chain_sound (h : Encodes g cols) (hw : Bounded d w) (z : ℕ) (bs : List Code)
    (hc : chain d cols w z bs = true) :
    let xs := bs.map (fun b => b.block g)
    RankChain g (span d w) xs ∧ z * blockBound g (span d w) xs ≤ frames d d := by
  induction bs generalizing w z with
  | nil =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, rank_eq hw] at hc
    exact ⟨hc.1, by simpa using hc.2⟩
  | cons b bs ih =>
    rw [chain, Bool.and_eq_true] at hc
    obtain ⟨hu, hr, hi⟩ := b.valid_eq h hw hc.1
    have H := ih (b.extend_lt h hw hu) _ hc.2
    dsimp only at H
    rw [b.extend_eq h, b.factor_eq h hw, Nat.mul_assoc] at H
    exact ⟨⟨b.commuting g, hr, hi, H.1⟩, H.2⟩

theorem bound (h : Encodes g cols) (z : ℕ) (bs : List Code)
    (hc : chain d cols [] z bs = true) :
    z * Nat.card (Subgroup.centralizer {g}) ≤ frames d d := by
  have H := chain_sound h (by simp [Bounded]) z bs hc
  dsimp only at H
  rw [span_nil] at H
  exact (Nat.mul_le_mul_left _ (centralizer_rank_bound g _ H.1)).trans H.2

def checks (d : ℕ) : List (List ℕ × ℕ) → List (List Code) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs => chain d p.1 [] p.2 b && checks d ps bs

theorem checks_sound {ps : List (List ℕ × ℕ)} {bs : List (List Code)}
    (h : checks d ps bs = true) :
    ∀ p ∈ ps, ∀ g : BasisChange d, Encodes g p.1 →
      p.2 * Nat.card (Subgroup.centralizer {g}) ≤ frames d d := by
  induction ps generalizing bs with
  | nil => simp
  | cons p ps ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [checks, Bool.and_eq_true] at h
      rw [List.forall_mem_cons]
      exact ⟨fun _ he => bound he p.2 b h.1, ih h.2⟩

theorem centralBounds {ms : List (List ℕ)} {ws : List ℕ} (bs : List (List Code))
    (h : checks d (ms.zip ws) bs = true) : CentralBounds d ms ws := checks_sound h

/-- Getrennte Reduktion kurzer Abschnitte begrenzt den Speicherbedarf
der Kernelprüfung bei langen Listen. -/
private theorem checks_split {ps : List (List ℕ × ℕ)} {bs : List (List Code)} {n : ℕ}
    (h : checks d (ps.take n) (bs.take n) = true)
    (ht : checks d (ps.drop n) (bs.drop n) = true) :
    checks d ps bs = true := by
  induction n generalizing ps bs with
  | zero => simpa using ht
  | succ n ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      cases bs with
      | nil => contradiction
      | cons b bs =>
        rw [List.take_succ_cons, List.take_succ_cons, checks, Bool.and_eq_true] at h
        rw [List.drop_succ_cons, List.drop_succ_cons] at ht
        rw [checks, Bool.and_eq_true]
        exact ⟨h.1, ih h.2 ht⟩

theorem checks_join {ps : List (List ℕ × ℕ)} {bs : List (List Code)} {i n : ℕ}
    (h : checks d ((ps.drop i).take n) ((bs.drop i).take n) = true)
    (ht : checks d (ps.drop (i+n)) (bs.drop (i+n)) = true) :
    checks d (ps.drop i) (bs.drop i) = true :=
  checks_split h (by rwa [List.drop_drop, List.drop_drop])

end Gruppen2048.Binary.CentralBits
