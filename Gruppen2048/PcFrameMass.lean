module

public import Gruppen2048.PcFrameBalance
public import Gruppen2048.PcFrameSum
public import Gruppen2048.PcFibreMass
public import Gruppen2048.PcLabelMap

/-!
# Massenformel für Rahmen

Die umorientierten Bilder eines Rahmens unter einer Familie injektiver linearer
Abbildungen bilden eine durch `I × Fin 6` indizierte Familie von Selbstabbildungen
der Rahmenmenge. Beschreiben Rahmen die Isomorphietypen mit Profil `p` und sind je
zwei Rahmen derselben Gruppe ausgeglichen, so liefert die Massenformel für Fasern
die Anzahl dieser Isomorphietypen.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-! ### Die Wirkung auf Rahmen -/

/-- Das umorientierte Bild eines Rahmens, wieder als Rahmen aufgefasst. -/
def frameAct {d : ℕ} {I : Type} (A : I → Vec d →ₗ[F] Vec d)
    (hinj : ∀ i, Function.Injective (A i)) (ij : I × Fin 6) (q : Frame d) : Frame d :=
  ⟨twist (A ij.1) ij.2 q, twist_good (A ij.1) (hinj ij.1) ij.2 q⟩

/-- Das zugrunde liegende Vektorpaar von `frameAct`. -/
theorem frameAct_val {d : ℕ} {I : Type} (A : I → Vec d →ₗ[F] Vec d)
    (hinj : ∀ i, Function.Injective (A i)) (ij : I × Fin 6) (q : Frame d) :
    (frameAct A hinj ij q).val = twist (A ij.1) ij.2 q :=
  rfl

/-- Ein Rahmen ist genau dann fest unter `frameAct`, wenn sein getwistetes Bild
mit dem zugrunde liegenden Paar übereinstimmt. -/
theorem frameAct_eq_self_iff {d : ℕ} {I : Type} (A : I → Vec d →ₗ[F] Vec d)
    (hinj : ∀ i, Function.Injective (A i)) (ij : I × Fin 6) (q : Frame d) :
    frameAct A hinj ij q = q ↔ twist (A ij.1) ij.2 q = q.val :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Die Anzahl der Fixpunkte von `frameAct` ist die Anzahl der festen Rahmen. -/
theorem card_fixed_frameAct {d : ℕ} {I : Type} (A : I → Vec d →ₗ[F] Vec d)
    (hinj : ∀ i, Function.Injective (A i)) (i : I) (j : Fin 6) :
    Nat.card {q : Frame d // frameAct A hinj (i, j) q = q} = fixedFrames (A i) j :=
  Nat.card_congr
    (Equiv.subtypeEquivRight (fun q => frameAct_eq_self_iff A hinj (i, j) q))

/-- Ausgeglichene Rahmen haben bis auf eine Permutation der Indizes dieselben Bilder. -/
theorem Balanced.exists_perm_frameAct {d : ℕ} {I : Type}
    {A : I → Vec d →ₗ[F] Vec d} (hinj : ∀ i, Function.Injective (A i))
    {q r : Frame d} (h : Balanced A q r) :
    ∃ σ : Equiv.Perm (I × Fin 6), ∀ ij : I × Fin 6,
      frameAct A hinj ij q = frameAct A hinj (σ ij) r := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun ij => Subtype.ext (hσ ij)⟩

/-! ### Endlichkeit und Summation -/

/-- Es gibt nur endlich viele Rahmen. -/
theorem finite_frame (d : ℕ) : Finite (Frame d) :=
  inferInstance

/-- Die Indexmenge `I × Fin 6` hat `6 · |I|` Elemente. -/
theorem card_index (I : Type) [Fintype I] :
    Nat.card (I × Fin 6) = Fintype.card I * 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]

/-- Die Gesamtzahl der Fixpunkte von `frameAct`, ausgedrückt durch die geschlossene
Formel `frameCount`. -/
theorem sum_fixed_frameAct {d : ℕ} {I : Type} [Fintype I]
    (A : I → Vec d →ₗ[F] Vec d) (hinj : ∀ i, Function.Injective (A i)) :
    ∑ ij : I × Fin 6, Nat.card {q : Frame d // frameAct A hinj ij q = q} =
      ∑ i : I, frameCount (fixedVectors (A i)) (fixedVectors ((A i).comp (A i)))
        (rotatingVectors (A i)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (Finset.sum_congr rfl (fun j _ => card_fixed_frameAct A hinj i j)).trans
    (frameCount_eq (A i))

/-! ### Der Hauptsatz -/

/-- Massenformel für Rahmen: Beschreiben die Rahmen die Gruppen mit Profil `p` bis auf
Isomorphie, ist die Beschreibung unter `frameAct` abgeschlossen und sind je zwei Rahmen
derselben Gruppe ausgeglichen, so ist die Summe der Fixrahmenzahlen das Produkt aus der
Anzahl der Isomorphietypen mit Profil `p` und der Anzahl der Indizes. -/
theorem mass_of_frames {d : ℕ} {I : Type} [Fintype I]
    (A : I → Vec d →ₗ[F] Vec d) (hinj : ∀ i, Function.Injective (A i))
    (p : List ℕ)
    (P : (G : Type) → [Group G] → Frame d → Prop)
    (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hc : ∀ (G : Type) [Group G] [Finite G], HasShape G p → ∃ x, P G x)
    (hr : ∀ x, ∃ (G : Type) (_ : Group G), HasShape G p ∧ P G x)
    (hi : ∀ {G H : Type} [Group G] [Group H] {x : Frame d},
      P G x → (G ≃* H) → P H x)
    (hu : ∀ {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {x : Frame d},
      HasShape G p → HasShape H p → P G x → P H x → Nonempty (G ≃* H))
    (hact : ∀ {G : Type} [Group G] [Finite G] {q : Frame d},
      HasShape G p → P G q → ∀ ij : I × Fin 6, P G (frameAct A hinj ij q))
    (hbal : ∀ {G : Type} [Group G] [Finite G] {q r : Frame d},
      HasShape G p → P G q → P G r → Balanced A q r) :
    ∑ i : I, frameCount (fixedVectors (A i)) (fixedVectors ((A i).comp (A i)))
        (rotatingVectors (A i)) =
      profileCount p * (Fintype.card I * 6) := by
  -- Die Rahmen bilden surjektiv auf die Isomorphietypen mit Profil `p` ab.
  obtain ⟨f, hsurj, hf⟩ := label_surjection p P hp hs hc hr hi hu
  -- Quelle und Ziel dieser Abbildung sind endlich.
  have := finite_frame d
  have := Finite.of_surjective f hsurj
  -- Die Wirkung erhält die Fasern.
  have hinv : ∀ (ij : I × Fin 6) (q : Frame d), f (frameAct A hinj ij q) = f q := by
    intro ij q
    obtain ⟨G, hG, hfin, hshape, hq, _⟩ := (hf q q).mp rfl
    exact (hf (frameAct A hinj ij q) q).mpr
      ⟨G, hG, hfin, hshape, hact hshape hq ij, hq⟩
  -- Rahmen derselben Faser sind ausgeglichen.
  have hperm : ∀ q r : Frame d, f q = f r →
      ∃ σ : Equiv.Perm (I × Fin 6), ∀ ij : I × Fin 6,
        frameAct A hinj ij q = frameAct A hinj (σ ij) r := by
    intro q r h
    obtain ⟨G, hG, hfin, hshape, hq, hr'⟩ := (hf q r).mp h
    have hb : Balanced A q r := hbal hshape hq hr'
    exact hb.exists_perm_frameAct hinj
  -- Anwendung der Massenformel für Fasern.
  have hmass := mass_of_fibres f hsurj (frameAct A hinj) hinv hperm
  calc
    ∑ i : I, frameCount (fixedVectors (A i)) (fixedVectors ((A i).comp (A i)))
        (rotatingVectors (A i)) =
        ∑ ij : I × Fin 6, Nat.card {q : Frame d // frameAct A hinj ij q = q} :=
      (sum_fixed_frameAct A hinj).symm
    _ = profileCount p * Nat.card (I × Fin 6) := hmass
    _ = profileCount p * (Fintype.card I * 6) := by rw [card_index I]

end Gruppen2048.PC.Plane
