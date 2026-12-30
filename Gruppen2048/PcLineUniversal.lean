module

public import Gruppen2048.PcLineActions

/-!
Eine Wirkung auf den markierten Faktoren über einer festen Präsentation
bestimmt die Wirkung über jedem Bild dieser Präsentation. Dazu steigt die
gegebene Abbildung durch den Kern der kanonischen Projektion ab.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

/-- Zur Prüfung einer Tabellenzeile reicht die universelle Elternpräsentation. -/
theorem lineAction_of_universal {rs : Code} {g : Images} {ps : List (ℕ × ℕ)}
    {H : Type} [Group H] {xs : List H} (hp : Presents rs xs)
    (h : ∀ p ∈ ps, ∀ {G : Type} [Group G] {φ : G →* H},
      HasLine φ rs xs p.1 → HasLine φ rs (substW xs g) p.2) :
    LineAction rs g ps := by
  intro K J _ _ χ ys hb p hm hl
  obtain ⟨A,_,q,ψ,ws,z,hq,hA,hmap,hz⟩ := hl
  obtain ⟨π,hπ,hw,_,_,hk⟩ := hp.project hA hb (liftCode_ok rs p.1)
  have hker : π.ker ≤ ψ.ker := by
    intro x hx
    rcases (hk x).mp hx with rfl | rfl
    · exact map_one ψ
    · exact hz
  obtain ⟨s,hs⟩ := hπ.hasRightInverse
  let ρ := π.liftOfRightInverseAux s hs ψ hker
  have hρ : ∀ x, ρ (π x) = ψ x := π.liftOfRightInverseAux_comp_apply s hs ψ hker
  have hx : xs.map ρ = ys := by
    rw [← hw, List.map_map, ← hmap]
    exact List.map_congr_left fun x _ => hρ x
  have hu : HasLine π rs xs p.1 :=
    ⟨A,_,MonoidHom.id A,π,ws,z,fun _ => rfl,hA,hw,(hk z).mpr (.inr rfl)⟩
  obtain ⟨B,_,u,β,vs,t,hu',hB,hv,ht⟩ := h p hm hu
  refine ⟨B,_,u.comp q,ρ.comp β,vs,t,?_,hB,?_,?_⟩
  · intro x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hu', hρ, hq]
  · change vs.map (ρ ∘ β) = substW ys g
    rw [← List.map_map, hv, substW_map, hx]
  · rw [MonoidHom.comp_apply, ht, map_one]

end Gruppen2048.PC.Mark
