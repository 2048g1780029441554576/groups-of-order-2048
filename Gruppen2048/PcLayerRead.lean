module

public import Gruppen2048.PcLayerMask
public import Gruppen2048.PcLayerCompare
public import Gruppen2048.PcFibreMasks
public import Gruppen2048.PcMarkUnique

/-!
# Auslesen aller markierten eindimensionalen Faktoren

Jede zulässige Faktorisierung ist surjektiv auf die eindimensionale
Erweiterung. Auf dem gemeinsamen Kern liefert sie deshalb einen
nichttrivialen binären Charakter. Dessen Träger bestimmt die Teilsumme
der Masken. Die ursprüngliche Maske und die Teilsumme sind normiert und
projizieren auf dieselbe Erzeugerliste, also stimmen sie überein.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
  {G H : Type} [Group G] [Group H] {φ : G →* H}
  {rs : Code} {xs : List H} {ws : List G} {b : ι → ℕ}

/-- Bitgrenze und Nullbits an den Pivotstellen bleiben bei jeder Summe
erhalten. Für eine realisierte Summe folgt die Zugehörigkeit zur Liste
der normierten Masken. -/
theorem maskSum_normal_of_realizes (hr : Bounded rs) (hb : ∀ i, b i ∈ normalBits rs)
    (t : List ι) (hreal : Realizes (liftCode rs (maskSum b t))) :
    maskSum b t ∈ normalBits rs := by
  have aux (s : List ι) : maskSum b s < 2 ^ liftSize rs ∧
      ∀ j ∈ pivots rs, (maskSum b s).testBit j = false := by
    induction s with
    | nil => exact ⟨Nat.two_pow_pos _,fun j _ => by simp [maskSum]⟩
    | cons i s ih =>
      obtain ⟨hi,_,hz⟩ := (mem_solutions hr (b i) (pivots rs)).mp (hb i)
      refine ⟨Nat.xor_lt_two_pow hi ih.1,fun j hj => ?_⟩
      rw [maskSum, Nat.testBit_xor, hz j hj, ih.2 j hj]
      rfl
  exact (mem_solutions hr _ _).mpr ⟨(aux t).1,hreal,(aux t).2⟩

variable {p : List ℕ} {test : Code → ℕ → Bool}

/-- Jedes zulässige normierte Bild über H liest eine nichtleere
Teilsumme der Koordinatenmasken aus. -/
theorem readsMasks.of_line (hp : Presents rs xs) (hready : Ready p test rs)
    (hh : HasShape H p) (hpos : 0 < p.length) (hφ : Function.Surjective φ)
    (hm : ws.map φ = xs) {e : φ.ker ≃* (∀ i, D i)} {z : ∀ i, D i}
    (hr : readsMasks φ e z rs ws b) (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i)
    (l : List ι) (hn : l.Nodup) (hl : ∀ i, i ∈ l)
    (hb : ∀ i, b i ∈ normalBits rs) {a : ℕ} (ha : a ∈ normalBits rs)
    (ht : test rs a = true) (h : HasLine φ rs xs a) :
    ∃ t : List ι, t.Sublist l ∧ t ≠ [] ∧ maskSum b t = a := by
  obtain ⟨A,_,q,ψ,ys,u,hq,hw,hy,hu⟩ := h
  have : Finite A := hw.finite
  have : Finite H := hp.finite
  obtain ⟨hψ,hne,hc,hker⟩ := hp.project_of_map hw hready.1 (liftCode_ok rs a) hy hu
  have hshape : HasShape A (p ++ [1]) := (hready.2 hw).1.mpr ht
  have hsurj : Function.Surjective q := by
    apply hshape.layer_surjective hh hpos ψ hψ (Extension.kernel_card ψ u hker hne) q
    rwa [show ψ.comp q = φ from MonoidHom.ext hq]
  let f := (q.comp φ.ker.subtype).comp e.symm.toMonoidHom
  have hf (x : ∀ i, D i) : f x = 1 ∨ f x = u :=
    (hker _).mp ((hq (e.symm x).val).trans (e.symm x).property)
  have hnz : ∃ x, f x ≠ 1 := by
    obtain ⟨x,hx⟩ := hsurj u
    have hxk : x ∈ φ.ker := MonoidHom.mem_ker.mpr (by rw [← hq, hx, hu])
    refine ⟨e ⟨x,hxk⟩, ?_⟩
    change q (e.symm (e ⟨x,hxk⟩)).val ≠ 1
    rw [e.symm_apply_apply]
    exact hx.symm ▸ hne
  obtain ⟨t,htl,htn,hpar⟩ :=
    binary_character z hall f u (sq_of_ker_pair ψ hne hker) hf hnz l hn hl
  have hmap : (ws.map q).map ψ = xs := by
    rw [List.map_map, ← hm]
    exact List.map_congr_left fun x _ => hq x
  have hv : relValues rs (ws.map q) = pads u (maskSum b t) (liftSize rs) := by
    rw [← relValues_map, show relValues rs ws = _ from hr, List.map_map]
    unfold pads
    apply List.map_congr_left
    intro j _
    rw [testBit_maskSum]
    exact hpar (fun i => (b i).testBit j)
  have hs := presents_of_pads hp hready.1 hmap hne hc hker hv
  have hs' := maskSum_normal_of_realizes hready.1 hb t ⟨A,_,_,hs⟩
  exact ⟨t,htl,htn,(hs.mark_unique hw hready.1 hs' ha ψ hne hc hker (hmap.trans hy.symm)).1⟩

end Gruppen2048.PC
