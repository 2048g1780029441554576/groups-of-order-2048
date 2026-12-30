module

public import Gruppen2048.LayerOrbMatch

/-! Die gemeinsame Liste a ist ein vollständiges Vertretersystem aller
Rahmen, insbesondere der von konkreten Labels abgelesenen Rahmen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Pilot5222

open Third Third.Wide Third.Pairing Orb

theorem orbAll (b : Frame 5 2 2 2) : ∃ i P, Link b (a i) P := by
  let E (i : Fin 8) := Submodule.span F (vectors (coeffCodec places_good5) (planes5.get i))
  let D (i : Fin 8) := (table (orbParents i)).1
  have hc (A : Datum 5 2 2) : ∃ i P, movedSpace P (middleSpace A.s) = E i := by
    obtain ⟨r,hr,P,hP⟩ := eight5 A le_rfl
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i,P,hP⟩
  have hs (i j : Fin 8) (P : First 5)
      (hp : movedSpace P (middleSpace (D i).s) = middleSpace (D j).s) : i = j := by
    have hi : ∀ i j, orbMiddle (orbParents i) = orbMiddle (orbParents j) → i = j := by
      decide +kernel
    apply hi
    rw [← orbMiddle_eq,← orbMiddle_eq]
    exact middleSig_move P hp
  obtain ⟨i,P,hP⟩ := reindex_middle E D hc hs b.1
  obtain ⟨j,R,hR⟩ := (orbOver i).transport P hP b.2
  exact ⟨⟨j.val,j.isLt⟩,R,hR⟩

theorem orbComplete : Complete a := fun p => orbAll (base p)

theorem orbUnique (b : Frame 5 2 2 2) : ∃! i, ∃ P, Link b (a i) P := by
  obtain ⟨i,P,hP⟩ := orbAll b
  refine ⟨i,⟨P,hP⟩,?_⟩
  rintro j ⟨_,hQ⟩
  exact orbSeparated j i _ (hQ.symm.trans hP)

theorem orbCount : Nat.card (Bases 5 2 2 2) = 12 := by
  let f (i : I) := key (a i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      obtain ⟨_,hp⟩ := key_eq.mp he
      exact orbSeparated i j _ hp
    · intro x
      obtain ⟨b,rfl⟩ := Quotient.exists_rep x
      obtain ⟨i,_,hp⟩ := orbAll b
      exact ⟨i,key_eq.mpr ⟨_,hp.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_fin]
  exact sizes.1

theorem orbAssemble (o : Starts a) (g : Groups a) (codes : ∀ i j, Row a o g i j) :
    profileCount [5,2,2,2] = 171709 :=
  assemble a orbSeparated orbComplete o g codes

#print axioms orbSeparated
#print axioms orbComplete
#print axioms orbUnique
#print axioms orbCount
#print axioms orbAssemble

end Gruppen2048.Binary.Fourth.Layer.Pilot5222
