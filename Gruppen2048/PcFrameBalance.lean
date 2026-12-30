module

public import Gruppen2048.PcFrameOrder

@[expose] public section

/-!
# Ausgeglichene Rahmen

Zwei Rahmen `q` und `r` heißen ausgeglichen bezüglich einer Familie `T` linearer
Abbildungen, wenn die Familien ihrer umorientierten Bilder bis auf eine Permutation
der Indexmenge `I × Fin 6` übereinstimmen.

Die Definitionen liegen im Namensraum `Gruppen2048.PC.Plane`, also bei `Frame`,
`orient` und `twist`.
-/

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

variable {d : ℕ} {I : Type}

/-- Die Bilder von `q` und `r` stimmen bis auf eine Permutation der Indizes überein. -/
def Balanced (T : I → Vec d →ₗ[F] Vec d) (q r : Frame d) : Prop :=
  ∃ σ : Equiv.Perm (I × Fin 6), ∀ i : I × Fin 6,
    twist (T i.1) i.2 q = twist (T (σ i).1) (σ i).2 r

/-! ### Balanced ist eine Äquivalenzrelation -/

theorem Balanced.refl (T : I → Vec d →ₗ[F] Vec d) (q : Frame d) : Balanced T q q :=
  ⟨Equiv.refl _, fun _ => rfl⟩

theorem Balanced.symm {T : I → Vec d →ₗ[F] Vec d} {q r : Frame d}
    (h : Balanced T q r) : Balanced T r q := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ.symm, fun i => ?_⟩
  have e := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem Balanced.trans {T : I → Vec d →ₗ[F] Vec d} {q r s : Frame d}
    (h : Balanced T q r) (h' : Balanced T r s) : Balanced T q s := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  exact ⟨σ.trans τ, fun i => (hσ i).trans (hτ (σ i))⟩

/-- Zusammenfassung der drei vorigen Aussagen. -/
theorem balanced_equivalence (T : I → Vec d →ₗ[F] Vec d) :
    Equivalence (Balanced T) :=
  ⟨Balanced.refl T, Balanced.symm, Balanced.trans⟩

/-! ### Komponentenweise Permutationen der Indexmenge -/

/-- Komponentenweise Permutation von `I × Fin 6`. -/
def permProd (σ : Equiv.Perm I) (τ : Equiv.Perm (Fin 6)) : Equiv.Perm (I × Fin 6) where
  toFun i := (σ i.1, τ i.2)
  invFun i := (σ.symm i.1, τ.symm i.2)
  left_inv i :=
    Prod.ext (Equiv.symm_apply_apply σ i.1) (Equiv.symm_apply_apply τ i.2)
  right_inv i :=
    Prod.ext (Equiv.apply_symm_apply σ i.1) (Equiv.apply_symm_apply τ i.2)

/-! ### Verhalten von `twist` unter Umorientierung und linearen Schritten -/

/-- Eine Umorientierung des Rahmens permutiert nur den Orientierungsindex, und zwar
unabhängig von der linearen Abbildung. -/
theorem twist_orient {q r : Frame d} {j : Fin 6}
    (h : r.val = orient j q.val.1 q.val.2) :
    ∃ τ : Equiv.Perm (Fin 6), ∀ (S : Vec d →ₗ[F] Vec d) (k : Fin 6),
      twist S k r = twist S (τ k) q := by
  obtain ⟨τ, hτ⟩ := orient_comp (d := d) j
  refine ⟨τ, fun S k => ?_⟩
  have h1 : S r.val.1 = (orient j (S q.val.1) (S q.val.2)).1 := by
    have e := congrArg Prod.fst (orient_map S j q.val.1 q.val.2)
    have e' : S r.val.1 = S (orient j q.val.1 q.val.2).1 := by rw [h]
    exact e'.trans e.symm
  have h2 : S r.val.2 = (orient j (S q.val.1) (S q.val.2)).2 := by
    have e := congrArg Prod.snd (orient_map S j q.val.1 q.val.2)
    have e' : S r.val.2 = S (orient j q.val.1 q.val.2).2 := by rw [h]
    exact e'.trans e.symm
  have hk := hτ k (S q.val.1) (S q.val.2)
  change orient k (S r.val.1) (S r.val.2) = orient (τ k) (S q.val.1) (S q.val.2)
  rw [h1, h2]
  exact hk

/-- Ein linearer Schritt `U` am Rahmen lässt sich in die Abbildung hineinziehen. -/
theorem twist_step {q r : Frame d} {U S S' : Vec d →ₗ[F] Vec d}
    (h : r.val = (U q.val.1, U q.val.2)) (hS : S.comp U = S') (k : Fin 6) :
    twist S k r = twist S' k q := by
  have a1 := congrArg Prod.fst h
  have a2 := congrArg Prod.snd h
  have b1 : r.val.1 = U q.val.1 := a1
  have b2 : r.val.2 = U q.val.2 := a2
  have h1 : S r.val.1 = S' q.val.1 := by
    have e := DFunLike.congr_fun hS q.val.1
    rw [b1]
    exact e
  have h2 : S r.val.2 = S' q.val.2 := by
    have e := DFunLike.congr_fun hS q.val.2
    rw [b2]
    exact e
  change orient k (S r.val.1) (S r.val.2) = orient k (S' q.val.1) (S' q.val.2)
  rw [h1, h2]

/-! ### Die beiden Hauptaussagen -/

/-- Umorientierte Rahmen sind ausgeglichen. -/
theorem balanced_orient (T : I → Vec d →ₗ[F] Vec d) {q r : Frame d} {j : Fin 6}
    (h : r.val = orient j q.val.1 q.val.2) : Balanced T q r := by
  -- Zuerst die umgekehrte Richtung, danach Symmetrie.
  have hrev : Balanced T r q := by
    obtain ⟨τ, hτ⟩ := twist_orient h
    refine ⟨permProd (Equiv.refl I) τ, fun i => ?_⟩
    exact hτ (T i.1) i.2
  exact hrev.symm

/-- Permutiert die Komposition mit `U` die Familie `T`, so sind ein Rahmen und sein
Bild unter `U` ausgeglichen. -/
theorem balanced_step (T : I → Vec d →ₗ[F] Vec d) {q r : Frame d}
    (U : Vec d →ₗ[F] Vec d)
    (h : r.val = (U q.val.1, U q.val.2))
    (hs : ∃ σ : Equiv.Perm I, ∀ i, (T i).comp U = T (σ i)) : Balanced T q r := by
  -- Zuerst die umgekehrte Richtung, danach Symmetrie.
  have hrev : Balanced T r q := by
    obtain ⟨σ, hσ⟩ := hs
    refine ⟨permProd σ (Equiv.refl (Fin 6)), fun i => ?_⟩
    exact twist_step h (hσ i.1) i.2
  exact hrev.symm

end Gruppen2048.PC.Plane
