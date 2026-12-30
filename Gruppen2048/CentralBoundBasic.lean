module

public import Gruppen2048.Conjugacy

/-!
# Stabilisatorketten mit zwei invarianten Unterräumen je Schritt

Ist H die aktuelle Gruppe und liegt u in U, aber nicht in L, so liegt
die gesamte H-Bahn von u in der Differenz U \\ L, falls beide Räume unter
H invariant sind. Der Bahnstabilisatorsatz liefert so eine obere Schranke
für den Index des nächsten Stabilisators. In der Kette werden stets alle
bereits behandelten Vektoren punktweise festgehalten.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d : ℕ}

/-- Jeder Basiswechsel in H bildet die Elemente von W wieder nach W ab. -/
def StableSpace (H : Subgroup (BasisChange d)) (W : Submodule F (Vec d)) : Prop :=
  ∀ a ∈ H, ∀ x ∈ W, a x ∈ W

theorem StableSpace.sup {H : Subgroup (BasisChange d)} {U W : Submodule F (Vec d)}
    (hu : StableSpace H U) (hw : StableSpace H W) : StableSpace H (U ⊔ W) := by
  intro a ha x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (hu a ha y hy) (hw a ha z hz)

theorem StableSpace.inf {H : Subgroup (BasisChange d)} {U W : Submodule F (Vec d)}
    (hu : StableSpace H U) (hw : StableSpace H W) : StableSpace H (U ⊓ W) :=
  fun a ha x hx ↦ ⟨hu a ha x hx.1, hw a ha x hx.2⟩

/-- Der zu fixierende Vektor und die zwei Räume für die Bahnschranke. -/
structure CentralStep (d : ℕ) where
  u : Vec d
  U : Submodule F (Vec d)
  L : Submodule F (Vec d)

namespace CentralStep

variable (s : CentralStep d) (H : Subgroup (BasisChange d))

def Valid : Prop :=
  s.L ≤ s.U ∧ s.u ∈ s.U ∧ s.u ∉ s.L ∧ StableSpace H s.U ∧ StableSpace H s.L

def stabilizer : Subgroup (BasisChange d) :=
  H ⊓ MulAction.stabilizer (BasisChange d) s.u

theorem mem_stabilizer (a : BasisChange d) :
    a ∈ s.stabilizer H ↔ a ∈ H ∧ a s.u = s.u := Iff.rfl

noncomputable def factor : ℕ :=
  2 ^ Module.finrank F s.U - 2 ^ Module.finrank F s.L

theorem factor_eq_card : s.factor = Nat.card s.U - Nat.card s.L := by
  rw [factor, Module.natCard_eq_pow_finrank (K := F) (V := s.U),
    Module.natCard_eq_pow_finrank (K := F) (V := s.L), Nat.card_zmod]

/-- Wegen der Invarianz unter der inversen Abbildung kann kein Bild
von u im ausgeschlossenen Unterraum L liegen. -/
theorem orbit_bound (hs : s.Valid H) :
    Nat.card (MulAction.orbit H s.u) ≤ s.factor := by
  obtain ⟨hle, hu, hl, hU, hL⟩ := hs
  have hsub : MulAction.orbit H s.u ⊆ (s.U : Set (Vec d)) \ (s.L : Set (Vec d)) := by
    intro x hx
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hx
    refine ⟨hU a.val a.property s.u hu, fun h ↦ hl ?_⟩
    have hh := hL a.val⁻¹ (H.inv_mem a.property) (a • s.u) h
    change a⁻¹ • (a • s.u) ∈ s.L at hh
    rwa [inv_smul_smul] at hh
  rw [s.factor_eq_card, Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard hsub).trans_eq ?_
  rw [Set.ncard_sdiff (show (s.L : Set (Vec d)) ⊆ s.U from hle)]
  rfl

/-- Der Stabilisator in H wird hier als Untergruppe des ursprünglichen
Basiswechselraums realisiert. -/
theorem card_eq_orbit_mul :
    Nat.card H = Nat.card (MulAction.orbit H s.u) * Nat.card (s.stabilizer H) := by
  let e : (s.stabilizer H) ≃ MulAction.stabilizer H s.u := {
    toFun a := ⟨⟨a.val, a.property.1⟩, a.property.2⟩
    invFun a := ⟨a.val.val, a.val.property, a.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Nat.card_congr e, ← Nat.card_prod]
  exact (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup H s.u)).symm

theorem card_bound (hs : s.Valid H) :
    Nat.card H ≤ s.factor * Nat.card (s.stabilizer H) :=
  (s.card_eq_orbit_mul H).le.trans (Nat.mul_le_mul_right _ (s.orbit_bound H hs))

end CentralStep

/-- Die letzte Gruppe soll trivial sein. Vorher ist in jedem Schritt die
Invarianz nur unter der jeweils verbleibenden Gruppe erforderlich. -/
def CentralChain (H : Subgroup (BasisChange d)) : List (CentralStep d) → Prop
  | [] => H = ⊥
  | s :: xs => s.Valid H ∧ CentralChain (s.stabilizer H) xs

/-- Produkt der Bahnschranken einer beliebigen gültigen Stabilisatorkette. -/
theorem central_chain_bound (H : Subgroup (BasisChange d)) (xs : List (CentralStep d))
    (h : CentralChain H xs) :
    Nat.card H ≤ (xs.map CentralStep.factor).prod := by
  induction xs generalizing H with
  | nil =>
    change H = ⊥ at h
    rw [h, Subgroup.card_bot]
    exact le_rfl
  | cons s xs ih =>
    obtain ⟨hs, hxs⟩ := h
    exact (s.card_bound H hs).trans (Nat.mul_le_mul_left s.factor (ih _ hxs))

end Gruppen2048.Binary
