module

public import Gruppen2048.PcLayerMask
public import Gruppen2048.PcLayerSurj
public import Gruppen2048.PcReduce

/-!
# Die Nullmaske verlängert kein nichtleeres Profil

Unter einem homomorphen Schnitt der Projektion bleiben alle Relationen
erfüllt. Die resultierende Bitmaske besteht nur aus Nullen. Bei einem
nichtleeren Elternprofil müsste ein solcher Schnitt für eine echte
Verlängerung surjektiv sein, obwohl er den nichttrivialen Kern verfehlt.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G H : Type} [Group G] [Group H] {rs : Code} {xs : List H}

/-- Jeder Schnitt einer Erweiterung mit Kern der Ordnung zwei liefert
eine Präsentation mit der Nullmaske. -/
theorem Presents.zero_split (hp : Presents rs xs) (hb : Bounded rs)
    (π : G →* H) (hk : Nat.card π.ker = 2) (f : H →* G) (hf : π.comp f = MonoidHom.id H) :
    ∃ z : G, z ≠ 1 ∧ π z = 1 ∧ Presents (liftCode rs 0) (xs.map f ++ [z]) := by
  obtain ⟨z,hz,hc,hker⟩ := projection_pair π hk
  have hm : (xs.map f).map π = xs := by
    rw [List.map_map]
    change xs.map (π.comp f) = xs
    rw [hf]
    exact List.map_id _
  have hone := (relValues_iff (b := 0) hb hp.rels.length (one_pow 2)
    (Subgroup.one_mem (Subgroup.center H))).mp
      ((liftCode_ok rs 0).relations_append_one hb xs hp.rels)
  refine ⟨z,hz,(hker z).mpr (Or.inr rfl),presents_of_pads hp hb hm hz hc hker ?_⟩
  rw [← relValues_map, hone, pads_map]
  simp [pads]

private theorem fst_card_two (H : Type) [Group H] :
    Nat.card (MonoidHom.fst H (Multiplicative (ZMod 2))).ker = 2 := by
  rw [MonoidHom.ker_fst, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
    Subgroup.card_bot, Subgroup.card_top, one_mul]
  change Nat.card (ZMod 2) = 2
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem Presents.realizes_zero (hp : Presents rs xs) (hb : Bounded rs) :
    Realizes (liftCode rs 0) := by
  obtain ⟨_,_,_,hq⟩ := hp.zero_split hb _ (fst_card_two H) _ MonoidHom.fst_comp_inl
  exact ⟨_,_,_,hq⟩

theorem Presents.zero_mem_normalBits (hp : Presents rs xs) (hb : Bounded rs) :
    0 ∈ normalBits rs :=
  (mem_solutions hb _ _).mpr ⟨Nat.two_pow_pos _,hp.realizes_zero hb,fun i _ => Nat.zero_testBit i⟩

theorem test_zero {p : List ℕ} {test : Code → ℕ → Bool}
    (hp : Presents rs xs) (hh : HasShape H p) (hr : Ready p test rs) (hpos : 0 < p.length) :
    test rs 0 = false := by
  have : Finite H := hp.finite
  let π := MonoidHom.fst H (Multiplicative (ZMod 2))
  let f := MonoidHom.inl H (Multiplicative (ZMod 2))
  have hk : Nat.card π.ker = 2 := fst_card_two H
  obtain ⟨z,hz,hπz,hq⟩ := hp.zero_split hr.1 π hk f MonoidHom.fst_comp_inl
  apply Bool.eq_false_iff.mpr
  intro ht
  have hg := (hr.2 hq).1.mpr ht
  have hπ : Function.Surjective π := fun x => ⟨f x,rfl⟩
  obtain ⟨x,hx⟩ := hg.layer_surjective hh hpos π hπ hk f (fun y => ⟨y,rfl⟩) z
  have hx1 : x = 1 := (congrArg π hx).trans hπz
  exact hz (hx.symm.trans ((congrArg f hx1).trans (map_one f)))

end Gruppen2048.PC
