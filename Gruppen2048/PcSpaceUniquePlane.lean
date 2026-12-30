module

public import Gruppen2048.PcSpaceBad

/-!
# Ebenen erfüllen die Eindeutigkeit des Schnitts

Hat `K` den Rang zwei und ist `K` nicht in `U` enthalten, so hat der
Schnitt `K ⊓ U` höchstens den Rang eins. Über dem Zweierkörper besitzt er
also höchstens zwei Elemente und damit höchstens einen Vektor ungleich null.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

/-- Ein Unterraum vom Rang `r` über dem Zweierkörper hat `2 ^ r` Elemente. -/
private theorem natCard_plane {d : ℕ} (S : Plane d) :
    Nat.card S = 2 ^ rankOf S := by
  have hc : Nat.card S = Nat.card F ^ rankOf S :=
    Module.natCard_eq_pow_finrank (K := F)
  have hF : Nat.card F = 2 := Nat.card_zmod 2
  rw [hF] at hc
  exact hc

/-- Jeder Unterraum ist endlich, da seine Kardinalzahl nicht null ist. -/
private theorem finite_underlying_plane {d : ℕ} (S : Plane d) : Finite S := by
  apply Nat.finite_of_card_ne_zero
  rw [natCard_plane S]
  exact pow_ne_zero _ two_ne_zero

/-- Ein Unterraum vom Rang höchstens eins hat höchstens zwei Elemente. -/
private theorem natCard_le_two {d : ℕ} (S : Plane d) (h : rankOf S ≤ 1) :
    Nat.card S ≤ 2 := by
  have hp : (2 : ℕ) ^ rankOf S ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) h
  rw [natCard_plane S]
  exact hp.trans (le_of_eq (pow_one 2))

/-- In einer Menge mit Null und höchstens zwei Elementen stimmen je zwei
von null verschiedene Elemente überein. -/
private theorem eq_of_natCard_le_two {M : Type*} [Zero M] [Finite M]
    (h : Nat.card M ≤ 2) {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  classical
  letI : Fintype M := Fintype.ofFinite M
  by_contra hab
  -- Andernfalls wären `0`, `a` und `b` drei verschiedene Elemente.
  have h3 : ({0, a, b} : Finset M).card = 3 :=
    Finset.card_eq_three.mpr ⟨0, a, b, ha.symm, hb.symm, hab, rfl⟩
  have hle := Finset.card_le_univ ({0, a, b} : Finset M)
  rw [h3] at hle
  rw [Nat.card_eq_fintype_card] at h
  omega

/-- Ein echter Schnitt mit einer Ebene hat höchstens den Rang eins. -/
private theorem rank_inf_le_one {d : ℕ} {K U : Plane d} (h : rankOf K = 2)
    (hn : ¬ K ≤ U) : rankOf (K ⊓ U) ≤ 1 := by
  by_contra hc
  have he : K ⊓ U = K := Submodule.eq_of_le_of_finrank_le inf_le_left (by
    change rankOf K ≤ rankOf (K ⊓ U)
    omega)
  exact hn (inf_eq_left.mp he)

/-- Ein Unterraum vom Rang zwei schneidet jeden Unterraum, der ihn nicht
enthält, in höchstens einem Vektor ungleich null. -/
theorem unique_of_rank_two {d : ℕ} {K : Plane d} (h : rankOf K = 2) :
    UniqueIntersection K := by
  intro U hn x hxK hxU hx0 y hyK hyU hy0
  haveI : Finite ↥(K ⊓ U) := finite_underlying_plane (K ⊓ U)
  have hc : Nat.card ↥(K ⊓ U) ≤ 2 :=
    natCard_le_two (K ⊓ U) (rank_inf_le_one h hn)
  -- Beide Vektoren werden als Elemente des Schnitts aufgefasst.
  let a : ↥(K ⊓ U) := ⟨x, Submodule.mem_inf.mpr ⟨hxK, hxU⟩⟩
  let b : ↥(K ⊓ U) := ⟨y, Submodule.mem_inf.mpr ⟨hyK, hyU⟩⟩
  have ha : a ≠ 0 := fun h0 => hx0 (congrArg Subtype.val h0)
  have hb : b ≠ 0 := fun h0 => hy0 (congrArg Subtype.val h0)
  have hab : a = b := eq_of_natCard_le_two hc ha hb
  exact congrArg Subtype.val hab

end Gruppen2048.Binary.Space
