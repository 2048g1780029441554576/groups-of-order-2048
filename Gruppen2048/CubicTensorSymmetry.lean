module

public import Gruppen2048.CubicIdCount

/-! Symmetrie der Fixpunktfasern über den Tensorabbildungen. Ein mit `P`
vertauschbarer Basiswechsel `Q` bildet die Fixpunkte von `P` auf sich ab und
führt dabei die Faser über `t` bijektiv in die Faser über `tensorMove Q t`
über. Für Tensoren mit eindimensionalem Träger lässt sich diese Bewegung
an den beiden Linearformen ablesen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Intrinsic

variable {d : ℕ} {P Q : First d}

/-! ### Hilfssätze -/

/-- In Charakteristik zwei hebt sich ein doppelter Summand auf. -/
private theorem symmetry_scalar_twice :
    ∀ p t : F, p = (p + t) + t := by decide

/-- Vertauscht `a` mit `b`, so auch mit dem Inversen von `b`. -/
theorem commutes_inv {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    a * b⁻¹ = b⁻¹ * a := by
  calc
    a * b⁻¹ = b⁻¹ * (b * a) * b⁻¹ := by rw [inv_mul_cancel_left]
    _ = b⁻¹ * (a * b) * b⁻¹ := by rw [h]
    _ = b⁻¹ * a := by rw [mul_assoc, mul_inv_cancel_right]

/-- Die Tensorkomponente wird durch den Transport bewegt. -/
theorem smul_tensor {e : ℕ} (Q : First d) (a : Intrinsic d e) :
    (Q • a).t = tensorMove Q a.t := rfl

/-- Ein mit `P` vertauschbarer Basiswechsel erhält die Fixpunkte von `P`. -/
theorem smul_fixed {e : ℕ} (h : P * Q = Q * P) {z : Intrinsic d e}
    (hz : z ∈ MulAction.fixedBy (Intrinsic d e) P) :
    Q • z ∈ MulAction.fixedBy (Intrinsic d e) P := by
  have hp : P • z = z := hz
  change P • (Q • z) = Q • z
  calc
    P • (Q • z) = (P * Q) • z := (mul_smul P Q z).symm
    _ = (Q * P) • z := by rw [h]
    _ = Q • (P • z) := mul_smul Q P z
    _ = Q • z := by rw [hp]

/-! ### Bewegung der Fasern -/

/-- Die Wirkung von `Q` als Bijektion zwischen den Fasern über `t` und
`tensorMove Q t`. Die Umkehrung ist die Wirkung des Inversen. -/
noncomputable def fiberMotion (h : P * Q = Q * P) (t : TensorFn d) (e : ℕ) :
    {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = t} ≃
      {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = tensorMove Q t} where
  toFun z :=
    ⟨⟨Q • z.val.val, smul_fixed h z.val.property⟩,
      (smul_tensor Q z.val.val).trans (congrArg (tensorMove Q) z.property)⟩
  invFun z :=
    ⟨⟨Q⁻¹ • z.val.val, smul_fixed (commutes_inv h) z.val.property⟩,
      (smul_tensor Q⁻¹ z.val.val).trans
        ((congrArg (tensorMove Q⁻¹) z.property).trans (tensorMove_inv_left Q t))⟩
  left_inv z := Subtype.ext (Subtype.ext (inv_smul_smul Q z.val.val))
  right_inv z := Subtype.ext (Subtype.ext (smul_inv_smul Q z.val.val))

/-- Die Fasern über `t` und `tensorMove Q t` sind gleich groß, sofern `Q`
mit `P` vertauscht. -/
theorem fiber_motion (h : P * Q = Q * P) (t : TensorFn d) (e : ℕ) :
    Nat.card {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = t} =
    Nat.card {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = tensorMove Q t} :=
  Nat.card_congr (fiberMotion h t e)

/-! ### Tensoren mit eindimensionalem Träger -/

/-- Stimmen die zurückgezogenen Linearformen von `a` mit denen von `b`
überein, die zweite nur bis auf Addition der ersten, so führt `Q` den
Tensor von `a` in den Tensor von `b` über. -/
theorem tensor_move_codes (a b : LineKey P)
    (hl : pullForm Q a.l = b.l)
    (hb : pullForm Q a.b = b.b ∨ pullForm Q a.b = b.b + b.l) :
    tensorMove Q a.tensor = b.tensor := by
  change tensorMove Q (lineTensor a.l a.b) = lineTensor b.l b.b
  rw [lineTensor_move, hl]
  -- Die Nichtausartung ist für `b` bekannt, daher wird von rechts gelesen.
  refine ((lineTensor_eq b.l b.b b.l (pullForm Q a.b) b.nz b.ne).mpr
    ⟨rfl, ?_⟩).symm
  rcases hb with h | h
  · exact Or.inl h.symm
  · right
    rw [h]
    apply LinearMap.ext
    intro x
    change b.b x = (b.b x + b.l x) + b.l x
    exact symmetry_scalar_twice (b.b x) (b.l x)

/-- Die Fasern über zwei Linientensoren, die durch einen mit `P`
vertauschbaren Basiswechsel verbunden sind, sind gleich groß. -/
theorem fiber_codes (h : P * Q = Q * P) (a b : LineKey P)
    (hl : pullForm Q a.l = b.l)
    (hb : pullForm Q a.b = b.b ∨ pullForm Q a.b = b.b + b.l) (e : ℕ) :
    Nat.card {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = a.tensor} =
    Nat.card {z : MulAction.fixedBy (Intrinsic d e) P // z.val.t = b.tensor} :=
  (fiber_motion h a.tensor e).trans (by rw [tensor_move_codes a b hl hb])

end Gruppen2048.Binary.Third.Intrinsic
