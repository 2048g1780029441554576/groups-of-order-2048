module

public import Gruppen2048.CubicFoldCount
public import Gruppen2048.CubicTensorSymmetry
public import Gruppen2048.CubicTensorFiber

/-!
# Bewegung der Trägerbeiträge

Ein mit `P` vertauschbarer Basiswechsel `Q` führt die Schicht zum Träger `L`
bijektiv in die Schicht zum zurückgezogenen Träger `L.map (pullPair Q)` über.
Dabei bleiben die Werte der Tensorschlüssel erhalten. Der Beitrag
`pieceCount` hängt daher nur von der Bahn des Trägers unter dem Zentralisator
von `P` ab, und es genügt, einen Vertreter je Bahn auszuwerten.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} {P Q : First d}

/-! ### Transport der Träger -/

/-- Der Rückzug entlang des Inversen hebt den Rückzug auf. -/
theorem motion_pull_inv (Q : Vec d ≃ₗ[F] Vec d) (x : Target d) :
    pullPair (Q⁻¹) (pullPair Q x) = x := by
  rw [← pullPair_mul, inv_mul_cancel, pullPair_one]

/-- Geht `K` durch `Q` aus `L` hervor, so geht `L` durch `Q⁻¹` aus `K`
hervor. -/
theorem motion_map_inv (Q : Vec d ≃ₗ[F] Vec d)
    {L K : Submodule F (Target d)} (hk : L.map (pullPair Q) = K) :
    K.map (pullPair (Q⁻¹)) = L := by
  subst hk
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp hx
    obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.mp hz
    have hxy : x = y :=
      hzx.symm.trans
        ((congrArg (fun w : Target d => pullPair (Q⁻¹) w) hyz.symm).trans
          (motion_pull_inv Q y))
    rw [hxy]
    exact hy
  · intro y hy
    exact Submodule.mem_map.mpr
      ⟨pullPair Q y, Submodule.mem_map.mpr ⟨y, hy, rfl⟩, motion_pull_inv Q y⟩

/-! ### Transport der Bedingungen an die Tensoren -/

/-- Die Zeilenraumbedingung zum vollen Koeffizientenraum bleibt unter jedem
Basiswechsel erhalten. -/
theorem motion_in_top (Q : Vec d ≃ₗ[F] Vec d) {t : TensorFn d}
    (ht : tensorIn t ⊤) : tensorIn (tensorMove Q t) ⊤ := by
  intro U
  obtain ⟨a, _, ha⟩ := tensorMove_inside Q ht U
  exact ⟨a, Submodule.mem_top, ha⟩

/-- Vertauscht `Q` mit `P`, so führt `Q` Fixpunkte von `P` in Fixpunkte
von `P` über. -/
theorem motion_fixed (h : P * Q = Q * P) {t : TensorFn d}
    (ht : tensorMove P t = t) :
    tensorMove P (tensorMove Q t) = tensorMove Q t :=
  calc
    tensorMove P (tensorMove Q t) = tensorMove (P * Q) t :=
      (tensorMove_mul P Q t).symm
    _ = tensorMove (Q * P) t :=
      congrArg (fun R : First d => tensorMove R t) h
    _ = tensorMove Q (tensorMove P t) := tensorMove_mul Q P t
    _ = tensorMove Q t := congrArg (tensorMove Q) ht

/-- Das Erzeugnis eines bewegten Tensors der Schicht zu `L` ist der bewegte
Träger. -/
theorem motion_span {L K : Submodule F (Target d)}
    (hk : L.map (pullPair Q) = K) (t : Layer P L) :
    tensorSpan (tensorMove Q t.val.val) = K :=
  (tensorMove_span Q t.val.val).trans
    ((congrArg (fun J : Submodule F (Target d) => J.map (pullPair Q))
      (layer_span P L t)).trans hk)

/-- Der bewegte Tensor gehört zur Familie des bewegten Trägers. -/
theorem motion_mem (h : P * Q = Q * P) {L K : Submodule F (Target d)}
    (hk : L.map (pullPair Q) = K) (t : Layer P L) :
    tensorMove Q t.val.val ∈ family P K :=
  (mem_family P K (tensorMove Q t.val.val)).mpr
    ⟨tensorMove_law Q (layer_spec P L t).1,
      motion_in_top Q (layer_spec P L t).2.1,
      motion_fixed h (layer_spec P L t).2.2.1,
      (motion_span hk t).le⟩

/-! ### Bewegung der Schichten -/

/-- Die Wirkung von `Q` als Abbildung von der Schicht zu `L` in die Schicht
zu `K`. -/
noncomputable def layerMap (h : P * Q = Q * P) {L K : Submodule F (Target d)}
    (hk : L.map (pullPair Q) = K) (t : Layer P L) : Layer P K :=
  ⟨⟨tensorMove Q t.val.val, motion_mem h hk t⟩, motion_span hk t⟩

/-- Der Tensor des Bildes ist der bewegte Tensor. -/
theorem layerMap_val (h : P * Q = Q * P) {L K : Submodule F (Target d)}
    (hk : L.map (pullPair Q) = K) (t : Layer P L) :
    (layerMap h hk t).val.val = tensorMove Q t.val.val :=
  rfl

/-- Die Schichten zu `L` und zum bewegten Träger `K` stehen in Bijektion. Die
Umkehrung ist die Bewegung mit dem Inversen von `Q`. -/
noncomputable def layerMotion (h : P * Q = Q * P)
    {L K : Submodule F (Target d)} (hk : L.map (pullPair Q) = K) :
    Layer P L ≃ Layer P K where
  toFun := layerMap h hk
  invFun := layerMap (Intrinsic.commutes_inv h) (motion_map_inv Q hk)
  left_inv t :=
    Subtype.ext (Subtype.ext (tensorMove_inv_left Q t.val.val))
  right_inv t :=
    Subtype.ext (Subtype.ext (tensorMove_inv_right Q t.val.val))

/-- Die Schichten zu `L` und zum bewegten Träger sind gleich groß. -/
theorem layer_card_motion (h : P * Q = Q * P)
    {L K : Submodule F (Target d)} (hk : L.map (pullPair Q) = K) :
    Nat.card (Layer P L) = Nat.card (Layer P K) :=
  Nat.card_congr (layerMotion h hk)

/-! ### Invarianz der Werte und der Beiträge -/

/-- Der Wert eines Tensorschlüssels ändert sich unter der Bewegung nicht. -/
theorem key_motion (h : P * Q = Q * P) (he : e ≤ 6) (L K : Supports P e)
    (hk : L.val.map (pullPair Q) = K.val) (t : Layer P L.val) :
    (key P L t).value = (key P K (layerMotion h hk t)).value :=
  calc
    (key P L t).value =
        Nat.card {z : MulAction.fixedBy (Intrinsic d e) P //
          z.val.t = t.val.val} :=
      (key P L t).value_fiber he
    _ = Nat.card {z : MulAction.fixedBy (Intrinsic d e) P //
          z.val.t = tensorMove Q t.val.val} :=
      Intrinsic.fiber_motion h t.val.val e
    _ = (key P K (layerMotion h hk t)).value :=
      ((key P K (layerMotion h hk t)).value_fiber he).symm

/-- Der Beitrag eines Trägers ist invariant unter allen Basiswechseln, die
mit `P` vertauschen. -/
theorem piece_motion (h : P * Q = Q * P) (he : e ≤ 6) (L K : Supports P e)
    (hk : L.val.map (pullPair Q) = K.val) :
    pieceCount P L.val e = pieceCount P K.val e := by
  let : Fintype (Layer P L.val) := Fintype.ofFinite (Layer P L.val)
  let : Fintype (Layer P K.val) := Fintype.ofFinite (Layer P K.val)
  calc
    pieceCount P L.val e = ∑ t : Layer P L.val, (key P L t).value :=
      (layer_count P L he).symm
    _ = ∑ t : Layer P K.val, (key P K t).value :=
      Fintype.sum_equiv (layerMotion h hk) _ _ (key_motion h he L K hk)
    _ = pieceCount P K.val e := layer_count P K he

end Gruppen2048.Binary.Third.Pairing.Fold
