module

public import Gruppen2048.CubicInterval

/-! Einschränkung invarianter Zwischenräume auf den oberen Raum `K`.

Die stabilen Unterräume `E` mit `I ≤ E ≤ K` entsprechen genau den stabilen
Unterräumen von `K`, die das Urbild von `I` enthalten. Die Endlichkeit von `V`
wird für keine der Aussagen benötigt und daher nicht vorausgesetzt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Interval

variable {V : Type} [AddCommGroup V] [Module F V]

/-- Die eingeschränkte Abbildung stimmt auf den Vektoren mit `f` überein. -/
theorem inside_val (f : V →ₗ[F] V) (K : Submodule F V) (hk : Stable f K) (x : K) :
    ((inside f K hk x : K) : V) = f (x : V) :=
  rfl

/-- Das Urbild eines stabilen Unterraums in `K` ist stabil. -/
theorem inside_stable (f : V →ₗ[F] V) (I K : Submodule F V)
    (hi : Stable f I) (hk : Stable f K) :
    Stable (inside f K hk) (I.comap K.subtype) := by
  intro x hx
  have hx' : (x : V) ∈ I := hx
  have hfx : f (x : V) ∈ I := hi (x : V) hx'
  exact hfx

/-- Für `I ≤ K` ist das Urbild von `I` in `K` linear isomorph zu `I`. -/
noncomputable def comapEquiv (I K : Submodule F V) (h : I ≤ K) :
    (I.comap K.subtype) ≃ₗ[F] I where
  toFun x := ⟨x.1.1, x.2⟩
  invFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Der Übergang zum Urbild in `K` erhält die Dimension. -/
theorem inside_dim (I K : Submodule F V) (h : I ≤ K) :
    Module.finrank F (I.comap K.subtype) = Module.finrank F I :=
  (comapEquiv I K h).finrank_eq

/-- Das Bild eines Unterraums von `K` liegt in `K`. -/
theorem map_inside_le (K : Submodule F V) (E : Submodule F K) :
    E.map K.subtype ≤ K := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
  exact y.2

/-- Bild und anschließendes Urbild ergeben wieder den Unterraum von `K`. -/
theorem comap_map_inside (K : Submodule F V) (E : Submodule F K) :
    (E.map K.subtype).comap K.subtype = E := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hx)
    have hyx : y = x := Subtype.ext hxy
    rw [← hyx]
    exact hy
  · intro hx
    exact Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

/-- Urbild und anschließendes Bild ergeben wieder `E`, falls `E ≤ K`. -/
theorem map_comap_inside (E K : Submodule F V) (h : E ≤ K) :
    (E.comap K.subtype).map K.subtype = E := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    exact hy
  · intro hx
    have hx' : (⟨x, h hx⟩ : K) ∈ E.comap K.subtype := hx
    exact Submodule.mem_map.mpr ⟨⟨x, h hx⟩, hx', rfl⟩

/-- Das Bild eines stabilen Unterraums von `K` ist stabil unter `f`. -/
theorem map_inside_stable (f : V →ₗ[F] V) (K : Submodule F V) (hk : Stable f K)
    (E : Submodule F K) (hE : Stable (inside f K hk) E) :
    Stable f (E.map K.subtype) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr ⟨inside f K hk y, hE y hy, rfl⟩

/-- Das Bild eines Unterraums von `K` hat dieselbe Dimension. -/
theorem map_inside_dim (K : Submodule F V) (E : Submodule F K) :
    Module.finrank F (E.map K.subtype) = Module.finrank F E := by
  have hd := inside_dim (E.map K.subtype) K (map_inside_le K E)
  rw [comap_map_inside K E] at hd
  exact hd.symm

/-- Das Urbild in `K` ist monoton. -/
theorem comap_inside_mono (I E K : Submodule F V) (h : I ≤ E) :
    I.comap K.subtype ≤ E.comap K.subtype := by
  intro x hx
  have hx' : (x : V) ∈ I := hx
  have hxE : (x : V) ∈ E := h hx'
  exact hxE

/-- Enthält `E` das Urbild von `I ≤ K`, so enthält das Bild von `E` den Raum `I`. -/
theorem le_map_inside (I K : Submodule F V) (h : I ≤ K) (E : Submodule F K)
    (hE : I.comap K.subtype ≤ E) : I ≤ E.map K.subtype := by
  intro x hx
  have hx' : (⟨x, h hx⟩ : K) ∈ I.comap K.subtype := hx
  exact Submodule.mem_map.mpr ⟨⟨x, h hx⟩, hE hx', rfl⟩

/-- Stabile Räume zwischen `I` und `K` entsprechen den stabilen Räumen in `K`
oberhalb des Urbilds von `I`. -/
noncomputable def restrictEquiv (f : V →ₗ[F] V) (I K : Submodule F V) (h : I ≤ K)
    (hk : Stable f K) (e : ℕ) :
    Between f I K e ≃ Between (inside f K hk) (I.comap K.subtype) ⊤ e where
  toFun E :=
    ⟨E.1.comap K.subtype,
      comap_inside_mono I E.1 K E.2.1,
      le_top,
      inside_stable f E.1 K E.2.2.2.1 hk,
      (inside_dim E.1 K E.2.2.1).trans E.2.2.2.2⟩
  invFun E :=
    ⟨E.1.map K.subtype,
      le_map_inside I K h E.1 E.2.1,
      map_inside_le K E.1,
      map_inside_stable f K hk E.1 E.2.2.2.1,
      (map_inside_dim K E.1).trans E.2.2.2.2⟩
  left_inv E := Subtype.ext (map_comap_inside E.1 K E.2.2.1)
  right_inv E := Subtype.ext (comap_map_inside K E.1)

/-- Die Anzahl stabiler Zwischenräume ändert sich bei Einschränkung auf `K` nicht. -/
theorem restrict_card (f : V →ₗ[F] V) (I K : Submodule F V) (h : I ≤ K)
    (hk : Stable f K) (e : ℕ) :
    Nat.card (Between f I K e) =
      Nat.card (Between (inside f K hk) (I.comap K.subtype) ⊤ e) :=
  Nat.card_congr (restrictEquiv f I K h hk e)

end Gruppen2048.Binary.Third.Interval
