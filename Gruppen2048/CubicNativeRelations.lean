module

public import Gruppen2048.CubicGraded
public import Gruppen2048.CubicSkew

/-! Native Relationen eines Zeugen: Ein Zeuge überträgt die affine Menge
`B x = L.square` und den Kern der Wirkung. Auf der affinen Menge bleiben die
Quadrate erhalten, auf dem Kern der schiefe Anteil des Faktorensystems.
Die Definition `skew t x y = t x y - t y x` stammt aus `CubicSkew`. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}
    {P : Vec d ≃ₗ[F] Vec d} {Q : Vec e ≃ₗ[F] Vec e} {Z : Vec h ≃ₗ[F] Vec h}
    {f : M ≃+ N} {l : Vec d → Vec e}

/-- Punkte, die wie das Quadrat wirken, gehen in ebensolche Punkte über. -/
theorem Witness.on_affine (a : Witness u v s s' P Q Z f l) (x : Vec d)
    (hx : B x = L.square) : C (P x) = K.square := by
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := Q.surjective b
  rw [← a.action_eq,hx,a.square_eq]

/-- Der Kern der Wirkung geht in den Kern der Wirkung über. -/
theorem Witness.on_zero (a : Witness u v s s' P Q Z f l) (x : Vec d)
    (hx : B x = 0) : C (P x) = 0 := by
  apply LinearMap.ext
  intro b
  obtain ⟨b,rfl⟩ := Q.surjective b
  rw [← a.action_eq,hx]
  simp only [LinearMap.zero_apply,map_zero]

/-- Auf der affinen Menge hängt das Quadrat nicht von der Hebung ab. -/
theorem Witness.square_on_affine (a : Witness u v s s' P Q Z f l) (x : Vec d)
    (hx : B x = L.square) : f (t x x) = r (P x) (P x) := by
  rw [a.diag_eq,a.on_affine x hx,twice,map_zero,zero_add]

/-- Auf dem Kern der Wirkung bleibt der schiefe Anteil erhalten. -/
theorem Witness.skew_on_zero (a : Witness u v s s' P Q Z f l)
    (hu : Over u s) (hv : Over v s') (x y : Vec d)
    (hx : B x = 0) (hy : B y = 0) :
    f (skew t x y) = skew r (P x) (P y) := by
  obtain ⟨w,h0,hw⟩ := normalized_lift K l a.zero
  -- Die Projektionen stimmen wegen der Relation für `cross` überein.
  have hp : ∀ x y, K.proj (f (t x y)) = K.proj (K.adjusted C r P w x y) := by
    intro x y
    rw [a.proj_eq,hu,proj_adjusted,hw,hw,hw,hv,eq_sub_iff_add_eq]
    exact a.cross_eq x y
  -- Die Diagonalen stimmen nach Voraussetzung überein.
  have hd : ∀ x, f (t x x) = K.adjusted C r P w x x := by
    intro x
    rw [adjusted_diag K C r P w h0,hw,a.diag_eq]
  obtain ⟨w',_,_,ht⟩ := translates_corrected u v P f w h0 a.intertwines hp hd
  -- Beide Wirkungsterme verschwinden.
  have hxy : f (t x y) + w' (x+y) =
      w' x + w' y + K.inc (C (P x) (K.proj (w' y))) + r (P x) (P y) := ht x y
  have hyx : f (t y x) + w' (y+x) =
      w' y + w' x + K.inc (C (P y) (K.proj (w' x))) + r (P y) (P x) := ht y x
  rw [a.on_zero x hx,LinearMap.zero_apply,map_zero,add_zero] at hxy
  rw [a.on_zero y hy,LinearMap.zero_apply,map_zero,add_zero,add_comm y x] at hyx
  -- Die Differenz der beiden Formeln enthält den Schnitt nicht mehr.
  change f (t x y - t y x) = r (P x) (P y) - r (P y) (P x)
  rw [map_sub]
  calc
    f (t x y) - f (t y x)
        = (f (t x y) + w' (x+y)) - (f (t y x) + w' (x+y)) := by abel
    _ = (w' x + w' y + r (P x) (P y)) - (w' y + w' x + r (P y) (P x)) := by
        rw [hxy,hyx]
    _ = r (P x) (P y) - r (P y) (P x) := by abel

end Gruppen2048.Binary.Third.Layers.Model
