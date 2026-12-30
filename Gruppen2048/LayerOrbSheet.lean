module

public import Gruppen2048.LayerOrbSweep

/-! Eine Tabelle für alle V-Bahnen über festem U. Die Anzahl ihrer
Zeilen ist die Anzahl der V-Vertreter. Ihre Spalten sind die aktiven
Symmetrien von U. Alle Matrixdaten werden im Kernel kontrolliert. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Pairing Third.Wide

variable {d e h k n : ℕ} {I J G : Type} {A : Datum d e h}

abbrev Column (A : Datum d e h) (q : Vec d → Vec e) (ps qs zs : List ℕ) :=
  (∀ (i : Fin (2^d)) j, bitMap e qs (q (unpack d i.val)) j =
    q (unpack d (applyBits ps i.val)) j) ∧
  (low A).Check (low A) (bitMap d ps) (bitMap e qs) (bitMap h zs)

theorem column_ok {P : First d} {ps qs zs : List ℕ} {q : Vec d → Vec e}
    (hq : ∀ x, quad A.s x = q x) (hp : Encodes P ps) (ht : Column A q ps qs zs) :
    ∃ (Q : First e) (Z : First h), A.Admits A (P,Q,Z) ∧ Z.toLinearMap = bitMap h zs := by
  have he : ∀ x, bitMap e qs (quad A.s x) = quad A.s (bitMap d ps x) := by
    intro x
    obtain ⟨i,rfl⟩ := (unpack_bijective d).surjective x
    rw [hq,hq,bitMap_eq hp,← hp.apply]
    exact funext (ht.1 i)
  obtain ⟨Q,Z,hg,_,hz⟩ := admit_columns (A := A) (B := A) (bitMap_as_linear hp) he ht.2
  exact ⟨Q,Z,hg,hz⟩

def family (b : I → Next A k) (i : I) : Frame d e h k := ⟨A,b i⟩

def Separate (a : I → Frame d e h k) :=
  ∀ i j P, Link (a i) (a j) P → i = j

def Covers (b : I → Next A k) (P : G → First d) :=
  ∀ i j R, Link (family b i) (family b j) R → ∃ t, Link (family b i) (family b j) (P t)

theorem covers_blocks {L : Type} {r m : ℕ} {E : Split d r m} {u : L → First r}
    (b : I → Next A k) (D : BlockData A.s E u) (hu : Supported E A.s)
    (v : G → L) (hall : ∀ g, LowerLink A A (rep E u g) → ∃ j, v j = g) :
    Covers b (fun t => rep E u (v t)) := by
  intro i j R hr
  obtain ⟨g,hg⟩ := upper_blocks (a := family b i) (b := family b j) D rfl hu hr
  have h : LowerLink A A (rep E u g) := by
    obtain ⟨q,z,_,hh,_,_⟩ := hg
    exact ⟨q,z,hh⟩
  obtain ⟨t,rfl⟩ := hall g h
  exact ⟨t,hg⟩

theorem sheet [Finite J] (b : I → Next A k)
    (P : G → First d) (ps qs zs : G → List ℕ) (hp : ∀ t, Encodes (P t) (ps t))
    (q : Vec d → Vec e) (hq : ∀ x, quad A.s x = q x)
    (ht : ∀ t, Column A q (ps t) (qs t) (zs t))
    (l : Points) (initial : I → ℕ) (codes : I → G → ℕ) (sel : J → I × G)
    (h0 : ∀ i, (high (family b i)).start l = initial i)
    (hc : ∀ i t, (high (family b i)).mark (bitMap d (ps t)) (bitMap h (zs t)) l = codes i t)
    (hs : ∀ i j t, initial i = codes j t → i = j)
    (hi : ∀ i j, codes (sel i).1 (sel i).2 = codes (sel j).1 (sel j).2 → i = j)
    (hd : Module.finrank F (allowed A) ≤ n) (hm : grass n k ≤ Nat.card J) :
    Above (family b) A ∧ (Covers b P → Separate (family b)) := by
  choose Q Z hg hz using fun t => column_ok hq (hp t) (ht t)
  have he (i : I) (t : G) : (high (family b i)).mark (P t).toLinearMap
      (Z t).toLinearMap l = codes i t := by rw [hz,bitMap_as_linear (hp t),hc]
  constructor
  · exact Above.sweep (a := family b) (fun j => b (sel j).1)
      (fun j => P (sel j).2) (fun j => Q (sel j).2) (fun j => Z (sel j).2)
      (fun j => hg (sel j).2) l (fun j => codes (sel j).1 (sel j).2)
      (fun j => he (sel j).1 (sel j).2) (fun {_ _} h => hi _ _ h) hd hm
      (fun j => ⟨(sel j).1,1,Link.refl _⟩)
  · intro h i j R hr
    obtain ⟨t,ht'⟩ := h i j R hr
    exact hs i j t ((h0 i).symm.trans ((upper_mark l (hg t) ht').trans (he j t)))

#print axioms sheet
#print axioms covers_blocks

end Gruppen2048.Binary.Fourth.Layer.Orb
