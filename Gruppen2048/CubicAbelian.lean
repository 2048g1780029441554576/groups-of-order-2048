module

public import Gruppen2048.CubicExtension
public import Mathlib.SetTheory.Cardinal.Finite

/-! Standardmodelle des abelschen Kerns. Zu jeder linearen Abbildung
`S : Vec e → Vec h` wird auf `Vec e × Vec h` eine abelsche Gruppe mit
`(u,a) + (v,b) = (u+v, a+b+S(u*v))` konstruiert. Das Verdoppeln in dieser
Gruppe wird genau durch `S` beschrieben. -/

@[expose] public section

namespace Gruppen2048.Binary.Third

variable {e h : ℕ}

/-! ### Träger und Koordinaten -/

/-- Der Träger des Standardmodells. Die Abbildung geht nur in die Addition ein. -/
def Carrier (_S : Vec e →ₗ[F] Vec h) : Type := Vec e × Vec h

/-- Das Element mit den Koordinaten `u` und `a`. -/
def carrierPair (S : Vec e →ₗ[F] Vec h) (u : Vec e) (a : Vec h) : Carrier S :=
  (u, a)

/-- Die Koordinate im Quotienten. -/
def carrierBase {S : Vec e →ₗ[F] Vec h} (x : Carrier S) : Vec e :=
  Prod.fst (α := Vec e) (β := Vec h) x

/-- Die Koordinate in der Faser. -/
def carrierFibre {S : Vec e →ₗ[F] Vec h} (x : Carrier S) : Vec h :=
  Prod.snd (α := Vec e) (β := Vec h) x

@[simp] theorem carrierBase_pair (S : Vec e →ₗ[F] Vec h) (u : Vec e) (a : Vec h) :
    carrierBase (carrierPair S u a) = u := rfl

@[simp] theorem carrierFibre_pair (S : Vec e →ₗ[F] Vec h) (u : Vec e) (a : Vec h) :
    carrierFibre (carrierPair S u a) = a := rfl

theorem carrierPair_eta {S : Vec e →ₗ[F] Vec h} (x : Carrier S) :
    carrierPair S (carrierBase x) (carrierFibre x) = x := rfl

/-- Die Koordinatenabbildung als Bijektion mit dem Produkt. -/
def carrierMap (S : Vec e →ₗ[F] Vec h) : Carrier S ≃ Vec e × Vec h where
  toFun x := (carrierBase x, carrierFibre x)
  invFun p := carrierPair S p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem carrierMap_apply (S : Vec e →ₗ[F] Vec h) (x : Carrier S) :
    carrierMap S x = (carrierBase x, carrierFibre x) := rfl

theorem carrierMap_symm_apply (S : Vec e →ₗ[F] Vec h) (p : Vec e × Vec h) :
    (carrierMap S).symm p = carrierPair S p.1 p.2 := rfl

/-- Elemente mit gleichen Koordinaten sind gleich. -/
theorem carrier_ext {S : Vec e →ₗ[F] Vec h} {x y : Carrier S}
    (hb : carrierBase x = carrierBase y) (hf : carrierFibre x = carrierFibre y) :
    x = y := by
  have t := congrArg₂ (carrierPair S) hb hf
  exact t

/-! ### Der symmetrische Kozyklus -/

/-- Im Körper mit zwei Elementen ist jedes Element idempotent. -/
theorem carrier_scalar_idem : ∀ x : F, x * x = x := by decide

/-- Der Korrekturterm der Addition. -/
def carrierTwist (S : Vec e →ₗ[F] Vec h) (u v : Vec e) : Vec h :=
  S (fun i => u i * v i)

theorem carrierTwist_comm (S : Vec e →ₗ[F] Vec h) (u v : Vec e) :
    carrierTwist S u v = carrierTwist S v u := by
  have t : (fun i => u i * v i : Vec e) = (fun i => v i * u i : Vec e) := by
    funext i
    exact mul_comm (u i) (v i)
  unfold carrierTwist
  rw [t]

theorem carrierTwist_add_left (S : Vec e →ₗ[F] Vec h) (u u' v : Vec e) :
    carrierTwist S (u + u') v = carrierTwist S u v + carrierTwist S u' v := by
  have t : (fun i => (u + u') i * v i : Vec e) =
      (fun i => u i * v i : Vec e) + (fun i => u' i * v i : Vec e) := by
    funext i
    exact add_mul (u i) (u' i) (v i)
  unfold carrierTwist
  rw [t, map_add]

theorem carrierTwist_add_right (S : Vec e →ₗ[F] Vec h) (u v v' : Vec e) :
    carrierTwist S u (v + v') = carrierTwist S u v + carrierTwist S u v' := by
  rw [carrierTwist_comm S u (v + v'), carrierTwist_add_left,
    carrierTwist_comm S v u, carrierTwist_comm S v' u]

theorem carrierTwist_zero_left (S : Vec e →ₗ[F] Vec h) (v : Vec e) :
    carrierTwist S 0 v = 0 := by
  have t : (fun i => (0 : Vec e) i * v i : Vec e) = 0 := by
    funext i
    exact zero_mul (v i)
  unfold carrierTwist
  rw [t, map_zero]

theorem carrierTwist_zero_right (S : Vec e →ₗ[F] Vec h) (u : Vec e) :
    carrierTwist S u 0 = 0 := by
  rw [carrierTwist_comm S u 0, carrierTwist_zero_left]

/-- Auf der Diagonale ist der Korrekturterm genau `S`. -/
theorem carrierTwist_self (S : Vec e →ₗ[F] Vec h) (u : Vec e) :
    carrierTwist S u u = S u := by
  have t : (fun i => u i * u i : Vec e) = u := by
    funext i
    exact carrier_scalar_idem (u i)
  unfold carrierTwist
  rw [t]

/-! ### Die Gruppenstruktur -/

instance carrierHasZero (S : Vec e →ₗ[F] Vec h) : Zero (Carrier S) where
  zero := carrierPair S 0 0

instance carrierHasAdd (S : Vec e →ₗ[F] Vec h) : Add (Carrier S) where
  add x y := carrierPair S (carrierBase x + carrierBase y)
    (carrierFibre x + carrierFibre y + S (fun i => carrierBase x i * carrierBase y i))

instance carrierHasNeg (S : Vec e →ₗ[F] Vec h) : Neg (Carrier S) where
  neg x := carrierPair S (carrierBase x) (-carrierFibre x - S (carrierBase x))

@[simp] theorem carrierBase_zero (S : Vec e →ₗ[F] Vec h) :
    carrierBase (0 : Carrier S) = 0 := rfl

@[simp] theorem carrierFibre_zero (S : Vec e →ₗ[F] Vec h) :
    carrierFibre (0 : Carrier S) = 0 := rfl

@[simp] theorem carrierBase_add {S : Vec e →ₗ[F] Vec h} (x y : Carrier S) :
    carrierBase (x + y) = carrierBase x + carrierBase y := rfl

theorem carrierFibre_add {S : Vec e →ₗ[F] Vec h} (x y : Carrier S) :
    carrierFibre (x + y) = carrierFibre x + carrierFibre y +
      carrierTwist S (carrierBase x) (carrierBase y) := rfl

@[simp] theorem carrierBase_neg {S : Vec e →ₗ[F] Vec h} (x : Carrier S) :
    carrierBase (-x) = carrierBase x := rfl

theorem carrierFibre_neg {S : Vec e →ₗ[F] Vec h} (x : Carrier S) :
    carrierFibre (-x) = -carrierFibre x - S (carrierBase x) := rfl

/-- Die Additionsformel in Koordinaten. -/
theorem carrierPair_add (S : Vec e →ₗ[F] Vec h) (u v : Vec e) (a b : Vec h) :
    carrierPair S u a + carrierPair S v b =
      carrierPair S (u + v) (a + b + S (fun i => u i * v i)) := rfl

/-- Die Formel für das Negative in Koordinaten. -/
theorem carrierPair_neg (S : Vec e →ₗ[F] Vec h) (u : Vec e) (a : Vec h) :
    -carrierPair S u a = carrierPair S u (-a - S u) := rfl

theorem carrier_add_assoc {S : Vec e →ₗ[F] Vec h} (x y z : Carrier S) :
    x + y + z = x + (y + z) := by
  apply carrier_ext
  · exact add_assoc (carrierBase x) (carrierBase y) (carrierBase z)
  · simp only [carrierFibre_add, carrierBase_add, carrierTwist_add_left,
      carrierTwist_add_right]
    abel

theorem carrier_add_comm {S : Vec e →ₗ[F] Vec h} (x y : Carrier S) :
    x + y = y + x := by
  apply carrier_ext
  · exact add_comm (carrierBase x) (carrierBase y)
  · simp only [carrierFibre_add]
    rw [carrierTwist_comm S (carrierBase y) (carrierBase x)]
    abel

theorem carrier_zero_add {S : Vec e →ₗ[F] Vec h} (x : Carrier S) : 0 + x = x := by
  apply carrier_ext
  · exact zero_add (carrierBase x)
  · simp only [carrierFibre_add, carrierFibre_zero, carrierBase_zero,
      carrierTwist_zero_left, zero_add, add_zero]

theorem carrier_add_zero {S : Vec e →ₗ[F] Vec h} (x : Carrier S) : x + 0 = x :=
  (carrier_add_comm x 0).trans (carrier_zero_add x)

theorem carrier_neg_add {S : Vec e →ₗ[F] Vec h} (x : Carrier S) : -x + x = 0 := by
  apply carrier_ext
  · exact twice (carrierBase x)
  · simp only [carrierFibre_add, carrierFibre_neg, carrierBase_neg,
      carrierTwist_self, carrierFibre_zero]
    abel

instance carrierAddCommGroup (S : Vec e →ₗ[F] Vec h) : AddCommGroup (Carrier S) where
  add_assoc := carrier_add_assoc
  zero_add := carrier_zero_add
  add_zero := carrier_add_zero
  neg_add_cancel := carrier_neg_add
  add_comm := carrier_add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

/-! ### Verdopplung -/

theorem carrierFibre_double {S : Vec e →ₗ[F] Vec h} (x : Carrier S) :
    carrierFibre (x + x) = S (carrierBase x) := by
  rw [carrierFibre_add, carrierTwist_self, twice (carrierFibre x), zero_add]

/-- Verdoppeln ist die Abbildung `S`, gefolgt von der Inklusion der Faser. -/
theorem carrier_double {S : Vec e →ₗ[F] Vec h} (x : Carrier S) :
    x + x = carrierPair S 0 (S (carrierBase x)) :=
  carrier_ext (twice (carrierBase x)) (carrierFibre_double x)

/-- Die Elemente mit trivialem Doppelten liegen genau über dem Kern von `S`. -/
theorem carrier_double_eq_zero_iff {S : Vec e →ₗ[F] Vec h} (x : Carrier S) :
    x + x = 0 ↔ S (carrierBase x) = 0 := by
  constructor
  · intro t
    have q := congrArg (carrierFibre (S := S)) t
    rw [carrierFibre_double] at q
    exact q
  · intro t
    exact carrier_ext (twice (carrierBase x)) ((carrierFibre_double x).trans t)

/-! ### Inklusion und Projektion -/

theorem carrierPair_zero_add (S : Vec e →ₗ[F] Vec h) (a b : Vec h) :
    carrierPair S 0 (a + b) = carrierPair S 0 a + carrierPair S 0 b := by
  apply carrier_ext
  · exact (add_zero (0 : Vec e)).symm
  · simp only [carrierFibre_add, carrierFibre_pair, carrierBase_pair,
      carrierTwist_zero_left, add_zero]

/-- Die Inklusion der Faser, `z ↦ (0,z)`. -/
def carrierInc (S : Vec e →ₗ[F] Vec h) : Vec h →+ Carrier S where
  toFun z := carrierPair S 0 z
  map_zero' := rfl
  map_add' := carrierPair_zero_add S

/-- Die Projektion auf den Quotienten, `(u,a) ↦ u`. -/
def carrierProj (S : Vec e →ₗ[F] Vec h) : Carrier S →+ Vec e where
  toFun x := carrierBase x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem carrierInc_apply (S : Vec e →ₗ[F] Vec h) (z : Vec h) :
    carrierInc S z = carrierPair S 0 z := rfl

theorem carrierProj_apply (S : Vec e →ₗ[F] Vec h) (x : Carrier S) :
    carrierProj S x = carrierBase x := rfl

theorem carrierInc_injective (S : Vec e →ₗ[F] Vec h) :
    Function.Injective (carrierInc S) := by
  intro a b t
  have q := congrArg (carrierFibre (S := S)) t
  exact q

theorem carrierProj_surjective (S : Vec e →ₗ[F] Vec h) :
    Function.Surjective (carrierProj S) := by
  intro u
  exact ⟨carrierPair S u 0, rfl⟩

/-- Der Kern der Projektion ist das Bild der Inklusion. -/
theorem carrier_exact (S : Vec e →ₗ[F] Vec h) (x : Carrier S) :
    carrierProj S x = 0 ↔ ∃ z, carrierInc S z = x := by
  constructor
  · intro t
    refine ⟨carrierFibre x, ?_⟩
    exact carrier_ext t.symm rfl
  · rintro ⟨z, rfl⟩
    exact rfl

theorem carrierInc_square (S : Vec e →ₗ[F] Vec h) (x : Carrier S) :
    carrierInc S (S (carrierProj S x)) = x + x :=
  (carrier_double x).symm

/-! ### Das Schichtenmodell -/

/-- Das Standardmodell mit vorgegebener Quadratabbildung `S`. -/
def standardLayers (S : Vec e →ₗ[F] Vec h) : Layers (Carrier S) e h where
  inc := carrierInc S
  proj := carrierProj S
  inj := carrierInc_injective S
  surj := carrierProj_surjective S
  exact := carrier_exact S
  square := S
  dbl := carrierInc_square S

theorem standardLayers_square (S : Vec e →ₗ[F] Vec h) :
    (standardLayers S).square = S := rfl

theorem standardLayers_inc (S : Vec e →ₗ[F] Vec h) (z : Vec h) :
    (standardLayers S).inc z = carrierPair S 0 z := rfl

theorem standardLayers_proj (S : Vec e →ₗ[F] Vec h) (u : Vec e) (a : Vec h) :
    (standardLayers S).proj (carrierPair S u a) = u := rfl

/-- Jede lineare Abbildung tritt als Quadratabbildung eines Schichtenmodells auf. -/
theorem layers_exists (S : Vec e →ₗ[F] Vec h) :
    ∃ L : Layers (Carrier S) e h, L.square = S :=
  ⟨standardLayers S, standardLayers_square S⟩

/-! ### Kardinalität -/

instance carrierFinite (S : Vec e →ₗ[F] Vec h) : Finite (Carrier S) :=
  Finite.of_equiv (Vec e × Vec h) (carrierMap S).symm

theorem carrier_card_vec (n : ℕ) : Nat.card (Vec n) = 2 ^ n := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem carrier_card (S : Vec e →ₗ[F] Vec h) :
    Nat.card (Carrier S) = 2 ^ e * 2 ^ h := by
  rw [Nat.card_congr (carrierMap S), Nat.card_prod, carrier_card_vec, carrier_card_vec]

end Gruppen2048.Binary.Third
