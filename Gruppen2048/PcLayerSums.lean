module

public import Gruppen2048.PcLayerMask
public import Gruppen2048.PcParityHom
public import Gruppen2048.PcKernelSlice
public import Gruppen2048.PcLayerTest
public import Gruppen2048.PcReduce

/-!
# Kriterium für eine mehrdimensionale letzte Schicht

Jede nichtleere Auswahl von Koordinaten liefert einen Charakter und damit
einen Quotienten mit eindimensionaler letzter Schicht. Die Relationsmaske
dieses Quotienten ist die XOR-Summe der gewählten Zeilen. Zusammen mit
der umgekehrten Zuordnung ergibt sich ein vollständiger Test auf das Profil.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {ι : Type} {D : ι → Type} [∀ i, Group (D i)]
  {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {φ : G →* H}
  {rs : Code} {xs : List H} {ws : List G}
  {e : φ.ker ≃* (∀ i, D i)} {z : ∀ i, D i} {b : ι → ℕ}

theorem readsMasks.quotient (hp : Presents rs xs) (hb : Bounded rs)
    (hφ : Function.Surjective φ) (hm : ws.map φ = xs)
    (hc : ∀ x ∈ φ.ker, x ^ 2 = 1 ∧ x ∈ Subgroup.center G)
    (hr : readsMasks φ e z rs ws b) (hz : ∀ i, z i ≠ 1)
    (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i)
    (t : List ι) (hn : t.Nodup) (ht : t ≠ []) :
    ∃ (N : Subgroup G) (_ : N.Normal) (hle : N ≤ φ.ker),
      Nat.card N * 2 = Nat.card φ.ker ∧ ∃ v : G ⧸ N,
        QuotientGroup.lift N φ hle v = 1 ∧
        Presents (liftCode rs (maskSum b t)) (ws.map (QuotientGroup.mk' N) ++ [v]) := by
  classical
  have hs : ∀ i, z i ^ 2 = 1 := by
    intro i
    rcases hall i (z i ^ 2) with h | h
    · exact h
    · exact absurd (mul_left_cancel ((sq _).symm.trans (h.trans (mul_one _).symm))) (hz i)
  obtain ⟨i, _⟩ := List.exists_mem_of_ne_nil t ht
  obtain ⟨f, hf, hne, hpar⟩ := parity_hom z hz hall hs (z i) (hs i) (hz i) t hn ht
  let g := f.comp e.toMonoidHom
  obtain ⟨x,hx⟩ := hne
  have hxx : g (e.symm x) ≠ 1 := by
    change f (e (e.symm x)) ≠ 1
    rwa [e.apply_symm_apply]
  obtain ⟨N,hnorm,hle,hcard,v,hv,hv2,hvc,hval⟩ :=
    kernel_slice φ.ker hc g (z i) (fun y => hf (e y)) ⟨_,hxx⟩
  let ψ := QuotientGroup.lift N φ hle
  have hmem : ψ v = 1 := by
    have hh := hval (e.symm x)
    rw [ite_eq_right hxx] at hh
    rw [← hh]
    exact (e.symm x).property
  have hpair : ∀ y, ψ y = 1 ↔ y = 1 ∨ y = v := by
    obtain ⟨u,_,_,hp'⟩ := projection_pair ψ (proj_ker_card hφ hle hcard)
    rwa [((hp' v).mp hmem).resolve_left hv]
  refine ⟨N,hnorm,hle,hcard,v,hmem,presents_of_pads (φ := ψ) hp hb ?_ hv hvc hpair ?_⟩
  · rw [List.map_map]
    exact hm
  · rw [← relValues_map, show relValues rs ws = _ from hr, List.map_map]
    unfold pads
    apply List.map_congr_left
    intro j _
    rw [testBit_maskSum]
    let a := fun i => (b i).testBit j
    let y : ∀ i, D i := fun i => if a i then z i else 1
    change QuotientGroup.mk' N (e.symm y).val = if bitSum a t then v else 1
    have he : g (e.symm y) = if bitSum a t then z i else 1 := by
      change f (e (e.symm y)) = _
      rw [e.apply_symm_apply]
      exact hpar a
    rw [hval, he]
    cases bitSum a t <;> simp [hz i]

/-- Leere und nichtleere Schichten werden vom selben Kriterium erfasst. -/
theorem readsMasks.shape_iff {p : List ℕ} {k : ℕ} {test : Code → ℕ → Bool}
    (hp : Presents rs xs) (hready : Ready p test rs) (hh : HasShape H p)
    (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^k) (hm : ws.map φ = xs)
    (hc : ∀ x ∈ φ.ker, x ^ 2 = 1 ∧ x ∈ Subgroup.center G)
    (hr : readsMasks φ e z rs ws b) (hz : ∀ i, z i ≠ 1)
    (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i)
    (l : List ι) (hn : l.Nodup) (hl : ∀ i, i ∈ l) :
    HasShape G (p ++ [k]) ↔
      ∀ t : List ι, t.Sublist l → t ≠ [] → test rs (maskSum b t) = true := by
  rw [hh.layer_test φ hφ hk hc]
  constructor
  · intro h t ht ht'
    obtain ⟨N,hN,hle,hcard,u,_,hq⟩ :=
      hr.quotient hp hready.1 hφ hm hc hz hall t (ht.nodup hn) ht'
    exact (hready.2 hq).1.mp (h N hN hle hcard)
  · intro h N _ hle hcard
    obtain ⟨t,ht,ht',u,hq⟩ := hr.line hp hready.1 hφ hm hall l hn hl hle hcard
    exact (hready.2 hq).1.mpr (h t ht ht')

end Gruppen2048.PC
