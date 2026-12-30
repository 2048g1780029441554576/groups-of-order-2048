module

public import Gruppen2048.PcEnumeration

/-!
Projektion einer markierten Präsentation. Ist `G` ein Lift von `H` mit
verlängertem Profil und Kern `{1, z}`, so ist der letzte Erzeuger jeder
angehobenen Präsentation von `G` gleich `z`, und die Bilder der übrigen
Erzeuger präsentieren `H`.
-/

@[expose] public section

namespace Gruppen2048.PC

/-! ### Hilfssätze über Kerne -/

/-- Zwei surjektive Homomorphismen mit gleichem Kern unterscheiden sich nur
um einen Isomorphismus der Bildgruppen. -/
theorem exists_mulEquiv_of_ker_eq {G H K : Type} [Group G] [Group H] [Group K]
    (π' : G →* H) (π : G →* K) (hπ' : Function.Surjective π')
    (hπ : Function.Surjective π) (hker : π'.ker = π.ker) :
    ∃ e : H ≃* K, ∀ x : G, e (π' x) = π x := by
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective π' hπ').symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ)), fun x => ?_⟩
  -- Der erste Isomorphismus schickt die Nebenklasse von `x` auf `π' x`.
  have h0 : QuotientGroup.quotientKerEquivOfSurjective π' hπ'
      (QuotientGroup.mk x : G ⧸ π'.ker) = π' x := rfl
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective π' hπ').symm (π' x) =
      (QuotientGroup.mk x : G ⧸ π'.ker) :=
    (MulEquiv.symm_apply_eq _).mpr h0.symm
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, h1]
  rfl

/-! ### Die markierte Projektion -/

/-- In einer angehobenen Präsentation von `G` ist der letzte Erzeuger das
nichttriviale Kernelement `z`, und die Projektion der übrigen Erzeuger
erfüllt die ursprüngliche Präsentation. -/
theorem Presents.project_mark {G H : Type} [Group G] [Group H] [Finite G]
    {rs : Code} {xs : List H} {ws : List G} {z u : G} {p : List ℕ} {d : ℕ}
    (hp : Presents rs xs) (hq : Presents (liftCode rs d) (ws ++ [u]))
    (hb : Bounded rs) (hg : HasShape G (p ++ [1])) (hh : HasShape H p)
    (π : G →* H) (hπ : Function.Surjective π)
    (hz : z ≠ 1) (hk : ∀ x : G, π x = 1 ↔ x = 1 ∨ x = z) :
    u = z ∧ Presents rs (ws.map π) := by
  -- Die Präsentation liefert eine zweite Projektion mit Kern `{1, u}`.
  obtain ⟨π', hπ', hmap, hu, _, hk'⟩ := hp.project hq hb (liftCode_ok rs d)
  -- Beide Kerne sind das letzte nichttriviale Glied der Reihe von `G`.
  have hker : π'.ker = π.ker :=
    (hg.ker_eq hh π' hπ' (card_ker_of_pair π' hu hk')).trans
      (hg.ker_eq hh π hπ (card_ker_of_pair π hz hk)).symm
  have huz : u = z := by
    have hmem : u ∈ π.ker := by
      rw [← hker]
      exact MonoidHom.mem_ker.mpr ((hk' u).mpr (Or.inr rfl))
    exact ((hk u).mp (MonoidHom.mem_ker.mp hmem)).resolve_left hu
  -- Der Vergleichsisomorphismus überführt `π'` in `π`.
  obtain ⟨e, he⟩ := exists_mulEquiv_of_ker_eq π' π hπ' hπ hker
  have hlist : xs.map e = ws.map π := by
    rw [← hmap, List.map_map]
    exact List.map_congr_left (fun x _ => he x)
  have hres := hp.map_equiv e
  rw [hlist] at hres
  exact ⟨huz, hres⟩

end Gruppen2048.PC
