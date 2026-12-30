module

public import Gruppen2048.PcFlagLinkClose
public import Gruppen2048.PcHom

/-!
Auf einer festen endlichen Gruppe ist die Erreichbarkeit zwischen zwei
Präsentationen desselben Codes umkehrbar. Der sie verbindende Automorphismus
wirkt injektiv und damit surjektiv auf den erreichbaren Abbildungen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

theorem Reach.reverse_of_presents {H : Type} [Group H] {rs : Code} {xs ys : List H}
    {ls : Moves} (hd : Reach ls xs ys) (hx : Presents rs xs) (hy : Presents rs ys) :
    Reach ls ys xs := by
  letI : Finite H := hx.finite
  obtain ⟨e,he⟩ := hx.exists_mulEquiv hy
  let S := {f : H → H // Reach ls xs (xs.map f)}
  let step : S → S := fun f => ⟨e ∘ f.val, by
    have hr := f.property.map e.toMonoidHom
    change Reach ls (xs.map e) ((xs.map f.val).map e) at hr
    rw [he,List.map_map] at hr
    exact hd.trans hr⟩
  have hi : Function.Injective step := by
    intro f g h
    apply Subtype.ext
    funext x
    exact e.injective (congrFun (congrArg Subtype.val h) x)
  obtain ⟨f,hf⟩ := (Finite.injective_iff_surjective.mp hi)
    (⟨id,by simp only [List.map_id]; exact Reach.refl⟩ : S)
  have heq : e ∘ f.val = id := congrArg Subtype.val hf
  have hr := f.property.map e.toMonoidHom
  change Reach ls (xs.map e) ((xs.map f.val).map e) at hr
  rwa [he,List.map_map,heq,List.map_id] at hr

theorem Flag.Link.close_reverse {rs : Code} {vs ps : List ℕ} {f g k : Images} {hs ls : Moves}
    {ws : List (List ℕ)} {last : List ℕ} (hb : Bounded rs)
    (hh : ∀ h ∈ hs, Preserves rs h)
    (hc : Flag.finishCheck rs f g k hs ls ws last = true) :
    Flag.Link rs vs ps f g hs ls true := by
  intro G H _ _ φ xs ys hx hy he hex hey hd
  have hr : Reach ls xs ys := Flag.Link.close hb hh hc hx hy he hex hey hd
  exact hr.reverse_of_presents hx hy

end Gruppen2048.PC.Mark
