module

public import Gruppen2048.PcLayerReady

/-!
# Ein ausgezeichneter Kommutator im Profil [2,2,3,4]

Eine Projektion auf die elementarabelsche Gruppe der Ordnung vier
identifiziert die erste Untergruppe der Reihe mit den Wörtern in den
letzten neun Erzeugern. Vertauschen zwei solche Erzeuger bis auf einen
festen zentralen Faktor der Ordnung zwei, so gilt das auch für Produkte.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Der Test prüft die Projektion, die zentrale Involution und die
Kommutatoren der neun Erzeuger. Die Wörter 4 und 8 müssen den
nichttrivialen Kommutator liefern. -/
def wCheck (rs : Code) : Bool :=
  rs.length == 11 &&
    isMap rs [⟨0,[1]⟩,⟨0,[]⟩] (Mark.ident 2 ++ List.replicate 9 0) &&
    terminal rs 7 &&
    mul rs 4 8 == mul rs 128 (mul rs 8 4) &&
    (List.range 9).all fun i => (List.range 9).all fun j =>
      let a := 2 ^ (2 + i)
      let b := 2 ^ (2 + j)
      mul rs a b == mul rs b a || mul rs a b == mul rs 128 (mul rs b a)

variable {G : Type} [Group G] {xs : List G} {rs : Code}

/-- Die beiden vorderen Erzeuger bilden eine Basis modulo dem ersten
Glied. Die übrigen Erzeuger beschreiben genau dieses Glied. -/
private theorem w_tail (hp : Presents rs xs) (hg : HasShape G [2,2,3,4])
    (hl : rs.length = 11)
    (hm : isMap rs [⟨0,[1]⟩,⟨0,[]⟩] (Mark.ident 2 ++ List.replicate 9 0) = true) :
    ∀ x : G, x ∈ series G 1 ↔ ∃ n : ℕ, x = word (xs.drop 2) n := by
  have : Finite G := hp.finite
  let base : Code := [⟨0,[1]⟩,⟨0,[]⟩]
  have hok : ok base = true := by unfold base; decide +kernel
  obtain ⟨H,_,ys,hq⟩ := realizes_of_ok hok
  have hs : series H 1 = ⊥ := by
    have he : ∀ i : Fin (2 ^ base.length), mul base i.val i.val = 0 := by
      unfold base
      decide +kernel
    apply series_one_iff.mpr
    intro x
    obtain ⟨i,rfl⟩ := hq.bij.2 x
    change word ys i.val ^ 2 = 1
    rw [sq,← hq.rels.word_mul,he i,word_zero]
  obtain ⟨π,hπ,hk,_,ht⟩ := hq.layer_projection (k := 9) hp hl hm
  have hle : series G 1 ≤ π.ker :=
    (Subgroup.map_eq_bot_iff _).mp ((series_map π hπ 1).trans hs)
  have hc : Nat.card (series G 1) = 2 ^ 9 := hg 1
  rw [Subgroup.eq_of_le_of_card_ge hle (hk.trans hc.symm).le]
  exact ht

private def swapBy (w x y : G) : Prop := x * y = y * x ∨ x * y = w * (y * x)

private theorem swapBy.flip {w x y : G} (hw : w ^ 2 = 1)
    (h : swapBy w x y) : swapBy w y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,← mul_assoc,← sq,hw,one_mul])

private theorem swapBy.mul {w x u y : G} (hw : w ^ 2 = 1) (hc : w ∈ Subgroup.center G)
    (hx : swapBy w x y) (hu : swapBy w u y) : swapBy w (x * u) y := by
  have hwx := Subgroup.mem_center_iff.mp hc x
  rcases hu with hu | hu <;> rcases hx with hx | hx
  · exact Or.inl (by rw [mul_assoc,hu,← mul_assoc,hx,mul_assoc])
  · exact Or.inr (by rw [mul_assoc,hu,← mul_assoc,hx,mul_assoc,mul_assoc])
  · exact Or.inr (by rw [mul_assoc,hu,← mul_assoc,hwx,mul_assoc,← mul_assoc x,hx,
      mul_assoc])
  · exact Or.inl (by rw [mul_assoc,hu,← mul_assoc,hwx,mul_assoc,← mul_assoc x,hx,
      mul_assoc w (y * x),← mul_assoc w w,← sq,hw,one_mul,mul_assoc])

private theorem swapBy.word_left {w y : G} (hw : w ^ 2 = 1) (hc : w ∈ Subgroup.center G)
    (us : List G) (h : ∀ x ∈ us, swapBy w x y) (n : ℕ) :
    swapBy w (word us n) y := by
  induction us generalizing n with
  | nil => exact Or.inl (by simp [word])
  | cons u us ih =>
    rw [List.forall_mem_cons] at h
    rw [word]
    split
    · exact swapBy.mul hw hc (ih h.2 _) h.1
    · exact ih h.2 _

private theorem swapBy.words {w : G} (hw : w ^ 2 = 1) (hc : w ∈ Subgroup.center G)
    (us : List G) (h : ∀ x ∈ us, ∀ y ∈ us, swapBy w x y) (m n : ℕ) :
    swapBy w (word us m) (word us n) := by
  apply swapBy.word_left hw hc
  intro x hx
  apply swapBy.flip hw
  exact swapBy.word_left hw hc us (fun y hy => h y hy x hx) _

/-- Der Kommutator der Wörter 4 und 8 ist das einzige nichttriviale
Element, das als Kommutator zweier Elemente des ersten Glieds auftritt. -/
theorem wCheck_sound (hp : Presents rs xs) (hb : Bounded rs)
    (hg : HasShape G [2,2,3,4]) (h : wCheck rs = true) :
    word xs 128 ≠ 1 ∧
    (∃ x ∈ series G 1, ∃ y ∈ series G 1, x * y = word xs 128 * (y * x)) ∧
    ∀ x ∈ series G 1, ∀ y ∈ series G 1,
      x * y = y * x ∨ x * y = word xs 128 * (y * x) := by
  simp only [wCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hl,hm⟩,ht⟩,he⟩,hpairs⟩ := h
  have htail := w_tail hp hg hl hm
  have hlen : xs.length = 11 := hp.rels.length.trans hl
  have hd : (xs.drop 2).length = 9 := by simp [hlen]
  have hgen (i : ℕ) (hi : i < (xs.drop 2).length) :
      word xs (2 ^ (2 + i)) = (xs.drop 2)[i] := by
    rw [List.getElem_drop,word_single _ _ (by omega)]
  have hmem (i : ℕ) (hi : i < (xs.drop 2).length) :
      word xs (2 ^ (2 + i)) ∈ series G 1 :=
    (htail _).mpr ⟨2 ^ i,(hgen i hi).trans (word_single _ _ hi).symm⟩
  have hw : word xs 128 ^ 2 = 1 ∧ word xs 128 ∈ Subgroup.center G :=
    (hp.terminal_iff hb 7 (by omega)).mp ht
  refine ⟨fun h1 => ?_,⟨word xs 4,hmem 0 (by omega),word xs 8,hmem 1 (by omega),?_⟩,?_⟩
  · have hn := hp.eq_zero_of_word_eq_one (a := 128) (by rw [hl]; decide) h1
    contradiction
  · rw [← hp.rels.word_mul,he,hp.rels.word_mul,hp.rels.word_mul]
  · intro x hx y hy
    obtain ⟨m,rfl⟩ := (htail x).mp hx
    obtain ⟨n,rfl⟩ := (htail y).mp hy
    apply swapBy.words hw.1 hw.2
    intro a ha b hb'
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb'
    rw [← hgen i hi,← hgen j hj]
    rcases hpairs i (by omega) j (by omega) with hc | hc
    · exact Or.inl (by rw [← hp.rels.word_mul,hc,hp.rels.word_mul])
    · exact Or.inr (by rw [← hp.rels.word_mul,hc,hp.rels.word_mul,hp.rels.word_mul])

end Gruppen2048.PC
