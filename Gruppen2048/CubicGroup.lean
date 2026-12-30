module

public import Gruppen2048.CubicExtension
public import Mathlib.Basic.Finite.Prod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Die Gruppe einer dreistufigen Erweiterung

Die Multiplikation `L.extension B t` ist genau dann assoziativ, wenn `t`
die verdrehte Kozykelbedingung `L.Cocycle B t` erfüllt. Ist `t` zusätzlich
normiert, so entsteht eine Gruppe auf `Vec d × M`. Der abelsche Kern `M`
darf dabei Elemente der Ordnung vier enthalten.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {d e h : ℕ}

/-! ## Assoziativität -/

/-- Die Abweichung von der Assoziativität in der zweiten Komponente hängt
nur von den ersten Komponenten ab und ist der Fehler der Kozykelbedingung. -/
theorem extension_assoc_sub (L : Layers M e h) (B : ActionData d e h)
    (t : Vec d → Vec d → M) (x y z : Vec d) (a b c : M) :
    (L.extension B t (L.extension B t (x, a) (y, b)) (z, c)).2 -
        (L.extension B t (x, a) (L.extension B t (y, b) (z, c))).2 =
      t x y + t (x + y) z - t x (y + z) - t y z -
        L.inc (B x (L.proj (t y z))) := by
  simp only [Layers.extension, map_add, L.proj_inc, LinearMap.add_apply, add_zero]
  abel

/-- Assoziativität der Erweiterung ist gleichbedeutend mit der
Kozykelbedingung. -/
theorem extension_assoc_iff (L : Layers M e h) (B : ActionData d e h)
    (t : Vec d → Vec d → M) :
    (∀ x y z, L.extension B t (L.extension B t x y) z =
      L.extension B t x (L.extension B t y z)) ↔ L.Cocycle B t := by
  constructor
  · intro ha x y z
    have hk := extension_assoc_sub L B t x y z 0 0 0
    have hs := congrArg Prod.snd (ha (x, 0) (y, 0) (z, 0))
    exact sub_eq_zero.mp (hk.symm.trans (sub_eq_zero.mpr hs))
  · intro hc
    rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
    apply Prod.ext
    · exact add_assoc x y z
    · have hk := extension_assoc_sub L B t x y z a b c
      exact sub_eq_zero.mp (hk.trans (sub_eq_zero.mpr (hc x y z)))

/-! ## Normierte Kozykel -/

/-- Ein normierter Kozykel zu den Schichten `L` und der Wirkung `B`. -/
structure Law (L : Layers M e h) (B : ActionData d e h)
    (t : Vec d → Vec d → M) : Prop where
  cocycle : L.Cocycle B t
  left : ∀ x, t 0 x = 0
  right : ∀ x, t x 0 = 0

/-- Das Paar `(0, 0)` ist linksneutral. -/
theorem extension_one_left {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} (u : L.Law B t) (g : Vec d × M) :
    L.extension B t (0, 0) g = g := by
  rcases g with ⟨x, a⟩
  apply Prod.ext
  · exact zero_add x
  · change 0 + a + L.inc (B 0 (L.proj a)) + t 0 x = a
    simp only [u.left, map_zero, LinearMap.zero_apply, zero_add, add_zero]

/-- Das Paar `(0, 0)` ist rechtsneutral. -/
theorem extension_one_right {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} (u : L.Law B t) (g : Vec d × M) :
    L.extension B t g (0, 0) = g := by
  rcases g with ⟨x, a⟩
  apply Prod.ext
  · exact add_zero x
  · change a + 0 + L.inc (B x (L.proj 0)) + t x 0 = a
    simp only [u.right, map_zero, add_zero]

/-- Die explizite Formel für das Linksinverse. Sie benötigt weder die
Normierung noch die Kozykelbedingung. -/
theorem extension_inv_left (L : Layers M e h) (B : ActionData d e h)
    (t : Vec d → Vec d → M) (g : Vec d × M) :
    L.extension B t
        (g.1, -g.2 - L.inc (B g.1 (L.proj g.2)) - t g.1 g.1) g =
      ((0, 0) : Vec d × M) := by
  rcases g with ⟨x, a⟩
  apply Prod.ext
  · exact twice x
  · change -a - L.inc (B x (L.proj a)) - t x x + a +
      L.inc (B x (L.proj a)) + t x x = 0
    abel

/-! ## Die Gruppe -/

/-- Die Trägermenge der von einem normierten Kozykel bestimmten Gruppe. -/
def Model {L : Layers M e h} {B : ActionData d e h}
    {t : Vec d → Vec d → M} (_u : L.Law B t) := Vec d × M

variable {L : Layers M e h} {B : ActionData d e h} {t : Vec d → Vec d → M}

/-- Das zugrunde liegende Paar eines Gruppenelements. -/
def Model.val {u : L.Law B t} (g : Model u) : Vec d × M := g

/-- Das Gruppenelement zu einem Paar. -/
def Model.of (u : L.Law B t) (p : Vec d × M) : Model u := p

/-- Die Gruppenstruktur mit der Multiplikation `L.extension B t`. -/
instance Model.instGroup (u : L.Law B t) : Group (Model u) where
  mul g k := Model.of u (L.extension B t g.val k.val)
  one := Model.of u (0, 0)
  inv g := Model.of u
    (g.val.1, -g.val.2 - L.inc (B g.val.1 (L.proj g.val.2)) - t g.val.1 g.val.1)
  mul_assoc := by
    intro g k l
    exact (extension_assoc_iff L B t).mpr u.cocycle g.val k.val l.val
  one_mul := by
    intro g
    exact extension_one_left u g.val
  mul_one := by
    intro g
    exact extension_one_right u g.val
  inv_mul_cancel := by
    intro g
    exact extension_inv_left L B t g.val

/-! ## Auswertung -/

@[simp] theorem Model.val_of (u : L.Law B t) (p : Vec d × M) :
    (Model.of u p).val = p := rfl

theorem Model.of_val {u : L.Law B t} (g : Model u) :
    Model.of u g.val = g := rfl

/-- Zwei Gruppenelemente mit gleichem Paar sind gleich. -/
theorem Model.val_injective {u : L.Law B t} :
    Function.Injective (Model.val (u := u)) := fun _ _ hg => hg

@[simp] theorem Model.val_mul {u : L.Law B t} (g k : Model u) :
    (g * k).val = L.extension B t g.val k.val := rfl

@[simp] theorem Model.val_one (u : L.Law B t) :
    (1 : Model u).val = ((0, 0) : Vec d × M) := rfl

@[simp] theorem Model.val_inv {u : L.Law B t} (g : Model u) :
    (g⁻¹).val =
      (g.val.1,
        -g.val.2 - L.inc (B g.val.1 (L.proj g.val.2)) - t g.val.1 g.val.1) := rfl

theorem Model.of_mul (u : L.Law B t) (p q : Vec d × M) :
    Model.of u p * Model.of u q = Model.of u (L.extension B t p q) := rfl

theorem Model.of_one (u : L.Law B t) :
    Model.of u (0, 0) = 1 := rfl

/-- Die Trägermenge als Bijektion mit dem Produkt. -/
def Model.equiv (u : L.Law B t) : Model u ≃ Vec d × M where
  toFun := Model.val
  invFun := Model.of u
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Die Ordnung -/

instance Model.instFinite [Finite M] (u : L.Law B t) : Finite (Model u) :=
  Finite.of_equiv (Vec d × M) (Model.equiv u).symm

private theorem card_vec_binary (n : ℕ) : Nat.card (Vec n) = 2 ^ n := by
  rw [Vec, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]

/-- Die Gruppenordnung. Für unendliches `M` sind beide Seiten null, daher
ist keine Endlichkeitsannahme nötig. -/
theorem Model.card (u : L.Law B t) :
    Nat.card (Model u) = 2 ^ d * Nat.card M := by
  rw [Nat.card_congr (Model.equiv u), Nat.card_prod, card_vec_binary]

end Gruppen2048.Binary.Third.Layers
