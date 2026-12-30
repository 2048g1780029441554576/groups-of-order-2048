module

public import Gruppen2048.PcFibreMasks
public import Gruppen2048.PcFibreCover

/-!
# Realisierung normierter Masken für eine zentrale Schicht

Jede Familie normierter Masken liefert über derselben Elterngruppe eine
zentrale Erweiterung. Umgekehrt lässt sich eine vorgegebene letzte
Schicht mit solchen Masken realisieren. Der Isomorphismus zur neuen
Realisierung respektiert die Projektion auf die Elterngruppe.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G H : Type} [Group G] [Group H] {k : ℕ} {rs : Code} {xs : List H}

/-- Koordinaten eines zentralen Kerns und gemeinsame Urbilder der
Erzeuger, deren Relationswerte die angegebenen Masken liefern. -/
def MaskModel (φ : G →* H) (rs : Code) (xs : List H) (b : Fin k → ℕ) : Prop :=
  ∃ (D : Fin k → Type) (_ : ∀ i, Group (D i)) (e : φ.ker ≃* (∀ i, D i))
      (z : ∀ i, D i) (ws : List G),
    Function.Surjective φ ∧ Nat.card φ.ker = 2^k ∧
    (∀ x ∈ φ.ker, x^2 = 1 ∧ x ∈ Subgroup.center G) ∧ (∀ i, z i ≠ 1) ∧
    (∀ i, ∀ x : D i, x = 1 ∨ x = z i) ∧ ws.map φ = xs ∧ readsMasks φ e z rs ws b

theorem Fibre.mask_model {T : Fin k → Type} [∀ i, Group (T i)]
    {π : ∀ i, T i →* H} {ys : ∀ i, List (T i)} {b : Fin k → ℕ} {z : ∀ i, T i}
    (hp : Presents rs xs) (hb : Bounded rs)
    (hq : ∀ i, Presents (liftCode rs (b i)) (ys i ++ [z i]))
    (hm : ∀ i, (ys i).map (π i) = xs) (hz : ∀ i, π i (z i) = 1) :
    MaskModel (Fibre.base π) rs xs b := by
  obtain ⟨hπ,hcard,hne,hall,hcent,ws,hw,hr⟩ := Fibre.exists_masks hp hb hq hm hz
  exact ⟨fun i => (π i).ker, inferInstance, Fibre.kerEquiv π, fun i => ⟨z i,hz i⟩, ws,
    Fibre.base_surjective hπ, by simpa using Fibre.ker_card hcard, hcent, hne, hall, hw, hr⟩

/-- Alle normierten Einzelmasken sind gleichzeitig realisierbar. -/
theorem Presents.realize_masks (hp : Presents rs xs) (hb : Bounded rs)
    (b : Fin k → ℕ) (hn : ∀ i, b i ∈ normalBits rs) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : G →* H), MaskModel φ rs xs b := by
  have h (i : Fin k) : ∃ (T : Type) (_ : Group T) (π : T →* H) (ys : List T) (z : T),
      Presents (liftCode rs (b i)) (ys ++ [z]) ∧ ys.map π = xs ∧ π z = 1 := by
    obtain ⟨T,_,vs,hp'⟩ := normal_sound hb (hn i)
    obtain ⟨ys,z,hq⟩ := split_lift (G := T) (rs := rs) (b := b i) ⟨vs,hp'⟩
    obtain ⟨π,_,hm,_,_,hk⟩ := hp.project hq hb (liftCode_ok rs (b i))
    exact ⟨T,_,π,ys,z,hq,hm,(hk z).mpr (Or.inr rfl)⟩
  choose T inst π ys z hq hm hz using h
  have : Finite H := hp.finite
  have : ∀ i, Finite (T i) := fun i => (hq i).finite
  exact ⟨Fibre.bundle π,_,inferInstance,Fibre.base π,Fibre.mask_model hp hb hq hm hz⟩

/-- Die aus einem Profil gewählten Masken rekonstruieren die gesamte
Gruppe bis auf Isomorphie über der gegebenen Projektion. -/
theorem HasShape.realized_masks [Finite G] {p : List ℕ} {t : Code → ℕ → Bool}
    (hg : HasShape G (p ++ [k])) (hh : HasShape H p) (φ : G →* H)
    (hφ : Function.Surjective φ) (hk : Nat.card φ.ker = 2^k)
    (hp : Presents rs xs) (hr : Ready p t rs) :
    ∃ b : Fin k → ℕ, (∀ i, b i ∈ normalBits rs) ∧ (∀ i, t rs (b i) = true) ∧
      ∃ (K : Type) (_ : Group K) (_ : Finite K) (ψ : K →* H) (e : G ≃* K),
        (∀ x, ψ (e x) = φ x) ∧ MaskModel ψ rs xs b := by
  have : Finite H := hp.finite
  obtain ⟨N,hn,hNK,⟨e,he⟩,hi⟩ := hg.fibre_cover hh φ hφ hk hp hr
  let π := Fibre.familyProj φ N hNK
  have h (i : Fin k) : ∃ (a : ℕ) (ys : List (G ⧸ N i)) (z : G ⧸ N i),
      a ∈ normalBits rs ∧ t rs a = true ∧ Presents (liftCode rs a) (ys ++ [z]) ∧
      ys.map (π i) = xs ∧ π i z = 1 := by
    obtain ⟨a,ha,ht,ys,z,hq,hm,hz⟩ := hi i
    exact ⟨a,ys,z,ha,ht,hq,hm,hz⟩
  choose b ys z hb ht hq hm hz using h
  exact ⟨b,hb,ht,Fibre.bundle π,_,Finite.of_equiv G e.toEquiv,Fibre.base π,e,he,
    Fibre.mask_model hp hr.1 hq hm hz⟩

end Gruppen2048.PC
