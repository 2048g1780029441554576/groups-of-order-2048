module

public import Gruppen2048.PcFrameLabel
public import Gruppen2048.PcEnumeration

/-!
# Verzweigungsschritt aus einer Karte

Eine Karte beschreibt die zulässigen Masken einer einzelnen Elterngruppe
durch die von null verschiedenen Vektoren eines binären Vektorraums.
Lineare Abbildungen, welche die beschriebene Gruppe nicht ändern, fassen
diese Vektoren zu Klassen zusammen. Trifft eine Liste von Vertretern jede
Klasse, so liefert sie die vollständige nächste Stufe der Aufzählung.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Die Abbildung `U` ändert die durch einen Vektor beschriebene Gruppe
nicht: Vor und nach Anwendung von `U` werden dieselben Gruppen beschrieben. -/
def FixesCodes {d : ℕ} (rs : Code) (bs : List ℕ) (U : Vec d →ₗ[F] Vec d) : Prop :=
  ∀ (x : Vec d) {G : Type} [Group G], HasCode G (liftCode rs (encode bs (U x))) ↔
    HasCode G (liftCode rs (encode bs x))

/-! ### Abgeschlossenheit der erlaubten Abbildungen -/

/-- Die Identität erhält alle beschriebenen Gruppen. -/
theorem FixesCodes.id {d : ℕ} (rs : Code) (bs : List ℕ) :
    FixesCodes rs bs (LinearMap.id : Vec d →ₗ[F] Vec d) := by
  intro x G inst
  exact Iff.rfl

/-- Die Verkettung zweier erlaubter Abbildungen ist erlaubt. -/
theorem FixesCodes.comp {d : ℕ} {rs : Code} {bs : List ℕ} {U V : Vec d →ₗ[F] Vec d}
    (hU : FixesCodes rs bs U) (hV : FixesCodes rs bs V) :
    FixesCodes rs bs (U.comp V) := by
  intro x G inst
  have h₁ : HasCode G (liftCode rs (encode bs (U (V x)))) ↔
      HasCode G (liftCode rs (encode bs (V x))) := hU (V x)
  have h₂ : HasCode G (liftCode rs (encode bs (V x))) ↔
      HasCode G (liftCode rs (encode bs x)) := hV x
  rw [LinearMap.comp_apply]
  exact h₁.trans h₂

/-- Eine Rechtsinverse einer erlaubten Abbildung ist ebenfalls erlaubt. -/
theorem FixesCodes.of_rightInverse {d : ℕ} {rs : Code} {bs : List ℕ}
    {U V : Vec d →ₗ[F] Vec d} (hU : FixesCodes rs bs U) (h : ∀ x : Vec d, U (V x) = x) :
    FixesCodes rs bs V := by
  intro x G inst
  have hx : HasCode G (liftCode rs (encode bs (U (V x)))) ↔
      HasCode G (liftCode rs (encode bs (V x))) := hU (V x)
  rw [h x] at hx
  exact hx.symm

/-! ### Zulässige Masken und die nächste Stufe -/

/-- Jede zulässige Maske wird durch eine Gruppe mit dem verlängerten Profil
verwirklicht, deren letzter Erzeuger das letzte Glied der Reihe erzeugt. -/
theorem viable_output_sound {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    (hr : Ready p t rs) {b : ℕ} (hb : b ∈ viable rs t) :
    Bounded (liftCode rs b) ∧ ∃ (H : Type) (_ : Group H) (xs : List H) (y : H),
      Presents (liftCode rs b) (xs ++ [y]) ∧ HasShape H (p ++ [1]) ∧
      ∀ v : H, v ∈ series H p.length ↔ v = 1 ∨ v = y := by
  obtain ⟨hm,ht⟩ := List.mem_filter.mp hb
  obtain ⟨H, _, ws, hp⟩ := normal_sound hr.1 hm
  obtain ⟨xs,y,hq⟩ := split_lift (G := H) (rs := rs) (b := b) ⟨ws,hp⟩
  exact ⟨liftCode_bounded hr.1 b, H, _, xs, y, hq, (hr.2 hq).1.mpr ht, (hr.2 hq).2 ht⟩

/-- Jede Gruppe mit verlängertem Profil über der Elterngruppe `rs` wird
durch eine zulässige Maske beschrieben. -/
theorem viable_output_cover {p : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    {G : Type} [Group G] [Finite G] (hr : Ready p t rs)
    (hg : HasShape G (p ++ [1])) (hp : HasCode (G ⧸ series G p.length) rs) :
    ∃ b ∈ viable rs t, HasCode G (liftCode rs b) := by
  obtain ⟨ss,hm,hs⟩ := hg.from_parent hr.1 hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ys,z,hq⟩ := split_lift hs
  have ht : t rs b = true := (hr.2 hq).1.mp hg
  exact ⟨b, List.mem_filter.mpr ⟨hb,ht⟩, hs⟩

/-- Treffen die Vertreter unter den erlaubten Abbildungen jeden von null
verschiedenen Vektor, so bilden ihre Masken die vollständige nächste Stufe. -/
theorem Chart.stage {d : ℕ} {I : Type} {bs p reps : List ℕ} {t : Code → ℕ → Bool} {rs : Code}
    (hc : Chart d bs (viable rs t)) (hst : Stage p t [rs])
    (A : I → Vec d →ₗ[F] Vec d) (hk : ∀ i, FixesCodes rs bs (A i))
    (hr : ∀ r ∈ reps, unpack d r ≠ 0)
    (hv : ∀ x : Vec d, x ≠ 0 → ∃ r ∈ reps, ∃ i : I, A i (unpack d r) = x) :
    Stage (p ++ [1]) growsFast (reps.map (fun r => liftCode rs (applyBits bs r))) := by
  have hready : Ready p t rs := hst.ready rs (List.mem_singleton.mpr rfl)
  -- Die Maske jedes Vertreters ist zulässig.
  have hmem : ∀ r ∈ reps, applyBits bs r ∈ viable rs t := by
    intro r hrm
    exact (hc.mem (applyBits bs r)).mpr ⟨unpack d r, hr r hrm, encode_apply hc.len r⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Abdeckung: Die Maske einer Gruppe wird auf einen Vertreter zurückgeführt.
    intro G inst fin hg
    obtain ⟨rs',hm,hp⟩ := hst.cover _ hg.parent
    have he : rs' = rs := List.mem_singleton.mp hm
    rw [he] at hp
    obtain ⟨b,hb,hs⟩ := viable_output_cover hready hg hp
    obtain ⟨x,hx,hxb⟩ := (hc.mem b).mp hb
    obtain ⟨r,hrm,i,hi⟩ := hv x hx
    have h₁ : HasCode G (liftCode rs (encode bs (A i (unpack d r)))) := by
      rw [hi, hxb]
      exact hs
    have h₂ : HasCode G (liftCode rs (encode bs (A i (unpack d r)))) ↔
        HasCode G (liftCode rs (encode bs (unpack d r))) := hk i (unpack d r)
    have h₃ : HasCode G (liftCode rs (encode bs (unpack d r))) := h₂.mp h₁
    rw [encode_apply hc.len r] at h₃
    exact ⟨liftCode rs (applyBits bs r), List.mem_map.mpr ⟨r,hrm,rfl⟩, h₃⟩
  · -- Der schnelle Test ist auf jedem Vertreter korrekt.
    intro ss hs
    obtain ⟨r,hrm,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hb,H,_,xs,y,hp,hh,hl⟩ := viable_output_sound hready (hmem r hrm)
    refine ⟨hb, ?_⟩
    intro G inst b ys z hq
    exact ⟨hp.growsFast_iff hh hl hb hq, hp.growsFast_last hh hl hb hq⟩
  · -- Jeder Vertreter wird durch eine Gruppe mit dem richtigen Profil verwirklicht.
    intro ss hs
    obtain ⟨r,hrm,rfl⟩ := List.mem_map.mp hs
    obtain ⟨_,H,_,xs,y,hp,hh,_⟩ := viable_output_sound hready (hmem r hrm)
    exact ⟨H,_,hh,_,hp⟩

/-- Die Anzahl der Vertreter beschränkt die Anzahl der Isomorphieklassen
mit dem verlängerten Profil. -/
theorem Chart.count_le {d : ℕ} {I : Type} {bs p reps : List ℕ} {t : Code → ℕ → Bool}
    {rs : Code} (hc : Chart d bs (viable rs t)) (hst : Stage p t [rs])
    (A : I → Vec d →ₗ[F] Vec d) (hk : ∀ i, FixesCodes rs bs (A i))
    (hr : ∀ r ∈ reps, unpack d r ≠ 0)
    (hv : ∀ x : Vec d, x ≠ 0 → ∃ r ∈ reps, ∃ i : I, A i (unpack d r) = x) :
    profileCount (p ++ [1]) ≤ reps.length := by
  have h := (Chart.stage hc hst A hk hr hv).count_le
  rw [List.length_map] at h
  exact h

end Gruppen2048.PC.Plane
