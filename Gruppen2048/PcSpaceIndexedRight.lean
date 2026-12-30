module

public import Gruppen2048.PcSpaceIndex

/-! Schnelle Prüfung der Rechtsmultiplikation über Blockzugriffe. Stellen die
Blocklisten die flachen Listen dar, so folgt aus `quickRight` das ursprüngliche
Zertifikat `rightCheck`. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Variante von `rightCheck`, die alle Einträge über `atBlock` liest. -/
def quickRight (n : ℕ) (ms : List (List (List ℕ))) (u : List ℕ)
    (perm inv : List (List ℕ)) : Bool :=
  (List.range n).all fun i =>
    decide (atBlock perm i < n) && (atBlock inv (atBlock perm i) == i) &&
      (atBlock ms (atBlock perm i) == u.map (applyBits (atBlock ms i)))

/-- Die Prüfung über Blockzugriffe liefert das Zertifikat für die flachen Listen. -/
theorem rightCheck_of_index {n : ℕ} {ms : List (List ℕ)} {u perm inv : List ℕ}
    {M : List (List (List ℕ))} {P Q : List (List ℕ)}
    (hm : represents n M ms) (hp : represents n P perm) (hq : represents n Q inv)
    (hc : quickRight n M u P Q = true) : rightCheck n ms u perm inv = true := by
  unfold quickRight at hc
  unfold rightCheck
  refine List.all_eq_true.mpr ?_
  intro i hi
  have hin : i < n := List.mem_range.mp hi
  have h : (decide (atBlock P i < n) && (atBlock Q (atBlock P i) == i) &&
      (atBlock M (atBlock P i) == u.map (applyBits (atBlock M i)))) = true :=
    List.all_eq_true.mp hc i hi
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  -- Die Schranke für den Bildindex erlaubt den Zugriff auf `Q` und `M`.
  have hlt : atBlock P i < n := of_decide_eq_true h1
  have eP : atBlock P i = perm[i]! := represents.get hp hin
  have eM : atBlock M i = ms[i]! := represents.get hm hin
  have eQ : atBlock Q (atBlock P i) = inv[atBlock P i]! := represents.get hq hlt
  have eN : atBlock M (atBlock P i) = ms[atBlock P i]! := represents.get hm hlt
  -- Übersetzung der drei Aussagen in Zugriffe auf die flachen Listen.
  rw [eQ, eP] at h2
  rw [eN, eM, eP] at h3
  rw [eP] at hlt
  change (decide (perm[i]! < n) && (inv[perm[i]!]! == i) &&
      (ms[perm[i]!]! == u.map (applyBits ms[i]!))) = true
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true hlt, h2⟩, h3⟩

end Gruppen2048.PC.Plane
