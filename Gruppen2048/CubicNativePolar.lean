module

public import Gruppen2048.CubicSkew
public import Gruppen2048.CubicSquareStep
public import Gruppen2048.CubicRetDifference

/-!
# Die Polarform der Quadrate auf einer affinen Nebenklasse

Es sei `t` ein normierter Kozykel zu den Schichten `L` und der Wirkung `B`.
Wirkt `a` wie die Quadratabbildung und wirken `x` und `y` trivial, so ist die
zweite Differenz der Funktion `v ↦ t v v` an der Stelle `a` in den Richtungen
`x` und `y` gerade der schiefe Anteil `skew t x y`. Alle beteiligten Werte
werden von zwei annulliert, daher überträgt sich die Identität auf jede
Spaltung `k` des Zweitorsionsanteils.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {d e h : ℕ} {M : Type} [AddCommGroup M] {L : Layers M e h}
    {B : ActionData d e h} {t : Vec d → Vec d → M} {k : M → Vec h}

/-- Die Summe zweier Elemente, deren Doppeltes verschwindet, hat ebenfalls
verschwindendes Doppeltes. -/
private theorem twoTorsion_add_aux {a b : M} (ha : a + a = 0) (hb : b + b = 0) :
    (a + b) + (a + b) = 0 := by
  rw [add_add_add_comm, ha, hb, add_zero]

/-- Die zweite Differenz der Quadrate im abelschen Kern `M`. -/
theorem affine_second_kernel (u : L.Law B t) (a x y : Vec d)
    (ha : B a = L.square) (hx : B x = 0) (hy : B y = 0) :
    t (a + x + y) (a + x + y) + t a a =
      t (a + x) (a + x) + t (a + y) (a + y) + skew t x y := by
  -- Quadrat zu `(a + x) + y`
  have h₁ : t (a + x + y) (a + x + y) =
      t (a + x) (a + x) + t y y + skew t (a + x) y :=
    square_step u (a + x) y (action_step ha hx) hy
  -- Quadrat zu `a + y`
  have h₂ : t (a + y) (a + y) = t a a + t y y + skew t a y :=
    square_step u a y ha hy
  -- Additivität des schiefen Anteils im affinen Fall
  have h₃ : skew t (a + x) y = skew t a y + skew t x y :=
    skew_affine u a x y ha hx hy
  rw [h₁, h₂, h₃]
  abel

/-- Die zweite Differenz der Quadrate nach Anwendung einer Spaltung `k` des
Zweitorsionsanteils. -/
theorem affine_second (u : L.Law B t) (hk : L.Splits k) (a x y : Vec d)
    (ha : B a = L.square) (hx : B x = 0) (hy : B y = 0) :
    k (t (a + x + y) (a + x + y)) + k (t a a) =
      k (t (a + x) (a + x)) + k (t (a + y) (a + y)) + k (skew t x y) := by
  -- Alle auftretenden Werte werden von zwei annulliert.
  have haxy : t (a + x + y) (a + x + y) + t (a + x + y) (a + x + y) = 0 :=
    square_two u (a + x + y) (action_step (action_step ha hx) hy)
  have haa : t a a + t a a = 0 := square_two u a ha
  have hax : t (a + x) (a + x) + t (a + x) (a + x) = 0 :=
    square_two u (a + x) (action_step ha hx)
  have hay : t (a + y) (a + y) + t (a + y) (a + y) = 0 :=
    square_two u (a + y) (action_step ha hy)
  have hs : skew t x y + skew t x y = 0 := skew_two u x y hx hy
  calc
    k (t (a + x + y) (a + x + y)) + k (t a a) =
        k (t (a + x + y) (a + x + y) + t a a) :=
      (hk.add _ _ haxy haa).symm
    _ = k (t (a + x) (a + x) + t (a + y) (a + y) + skew t x y) :=
      congrArg k (affine_second_kernel u a x y ha hx hy)
    _ = k (t (a + x) (a + x) + t (a + y) (a + y)) + k (skew t x y) :=
      hk.add _ _ (twoTorsion_add_aux hax hay) hs
    _ = k (t (a + x) (a + x)) + k (t (a + y) (a + y)) + k (skew t x y) :=
      congrArg (· + k (skew t x y)) (hk.add _ _ hax hay)

end Gruppen2048.Binary.Third.Layers
