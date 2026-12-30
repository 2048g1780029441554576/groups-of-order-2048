module

public import Gruppen2048.LayerSwitchDeck
public import Gruppen2048.LayerSwitchOrder

/-! Wiederverwendung der bereits geprüften Wortdaten und
Stabilisatorordnungen des Rahmenbuchs. -/
@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Pairing Third.Wide Third.Support Orb Root Big
variable {r n d e h m t : ℕ} {ps : Places} {hp : GoodPlaces (r+n) m ps}
    {z : Setup r n e t} {hz : z.Ok m ps}

theorem Deck.checked {p : Piece hp z hz h 1} {xs : List Deck.Card}
    (ho : Deck.Ordered p xs) (hf : Big.Fits hp e z.x.src)
    (i : Fin xs.length) :
    (xs.get i).1.lower (r+n) e h z.cs = true ∧
    (xs.get i).2.ok (r+n) e h 1 z.cs (xs.get i).1 = true := by
  obtain ⟨hl,ha⟩ := List.forall₂_iff_get.mp (ho hf)
  obtain ⟨hw,hu,_⟩ := ha i.val (hl.symm ▸ i.isLt) i.isLt
  exact ⟨hw,hu⟩

def weights (xs : Book) := xs.map fun u => (u.map Prod.snd).sum

theorem stab_card {a : Frame d e h 1} {ls : List Line} (hl : ForFrame a ls) :
    Nat.card (stab a) = (ls.map Prod.snd).sum := by
  let := Fintype.ofFinite (stab a)
  have ht := hl.sum (fun _ => 1) (fun _ _ _ _ _ => rfl)
  have hv : Orb.value (fun _ : First d => 1) = Prod.snd := by funext x; simp [Orb.value]
  simpa [Orb.total,hv,Nat.card_eq_fintype_card,Function.comp_def] using ht

theorem from_book {a : Fin n → Frame d e h 1} {ls : Book} (hl : Listed a ls)
    (i : Fin n) : Nat.card (stab (a i)) = (weights ls)[i.val]! := by
  have hi : i.val < ls.length := hl.1.symm ▸ i.isLt
  rw [stab_card (hl.2 i),weights,getElem!_pos _ _ (by simpa using hi),
    getElem!_pos _ _ (by simpa using hi),List.getElem_map]

#print axioms Deck.checked
#print axioms stab_card
#print axioms from_book
end Gruppen2048.Binary.Fourth.Layer.Switch
