module

public import Gruppen2048.CubicFoldDefs

/-!
# Zerlegung der Tensorschlüssel nach ihrem Träger

Jeder Tensorschlüssel `u` besitzt als Träger das Erzeugnis `tensorSpan u.t`.
Dieses ist nichttrivial, stabil unter `P` und hat höchstens die Dimension `e`.
Umgekehrt liefert jeder Tensor, dessen Erzeugnis genau ein solcher Unterraum
`L` ist, wieder einen Schlüssel. Die Tensorsumme zerfällt daher in eine
Summe über alle Träger und die jeweils zugehörige Schicht.
-/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} (P : First d)

/-! ### Eigenschaften einer Schicht -/

/-- Das Erzeugnis eines Tensors der Schicht zu `L` ist genau `L`. -/
theorem layer_span (L : Submodule F (Target d)) (t : Layer P L) :
    tensorSpan t.val.val = L :=
  t.property

/-- Die Bedingungen der Familie, ausgesprochen für ein Element der Schicht. -/
theorem layer_spec (L : Submodule F (Target d)) (t : Layer P L) :
    tensorLaw t.val.val ∧ tensorIn t.val.val ⊤ ∧
      tensorMove P t.val.val = t.val.val ∧ tensorSpan t.val.val ≤ L :=
  (mem_family P L t.val.val).mp t.val.property

/-- Der Zeilenraum eines Tensors der Schicht zu `L` hat die Dimension von `L`. -/
theorem layer_rows_finrank (L : Submodule F (Target d)) (t : Layer P L) :
    Module.finrank F (tensorRows t.val.val) = Module.finrank F L :=
  (tensor_rows_finrank t.val.val (layer_spec P L t).2.1).trans
    (congrArg (fun J : Submodule F (Target d) => Module.finrank F J)
      (layer_span P L t))

/-! ### Vom Träger zum Schlüssel -/

/-- Ein zulässiger Träger und ein Tensor seiner Schicht ergeben einen
Tensorschlüssel. -/
def key (L : Supports P e) (t : Layer P L.val) : Intrinsic.TensorKey P e where
  t := t.val.val
  ht := (layer_spec P L.val t).2.2.1
  quad := (layer_spec P L.val t).2.1
  law := (layer_spec P L.val t).1
  nonzero := fun h => L.property.1 ((layer_span P L.val t).symm.trans h)
  small := (layer_rows_finrank P L.val t).le.trans L.property.2.1

/-- Der Tensor des Schlüssels ist der gegebene Tensor. -/
theorem key_t (L : Supports P e) (t : Layer P L.val) :
    (key P L t).t = t.val.val :=
  rfl

/-- Das Erzeugnis des Schlüssels ist der gegebene Träger. -/
theorem key_span (L : Supports P e) (t : Layer P L.val) :
    tensorSpan (key P L t).t = L.val :=
  layer_span P L.val t

/-- Die Dimension des Zeilenraums hängt nur vom Träger ab. -/
theorem key_rows_finrank (L : Supports P e) (t : Layer P L.val) :
    Module.finrank F (tensorRows (key P L t).t) = Module.finrank F L.val :=
  layer_rows_finrank P L.val t

/-- Auch die verbleibende Lücke hängt nur vom Träger ab. -/
theorem key_gap (L : Supports P e) (t : Layer P L.val) :
    (key P L t).gap = e - Module.finrank F L.val :=
  congrArg (fun n : ℕ => e - n) (key_rows_finrank P L t)

/-! ### Vom Schlüssel zum Träger -/

/-- Die Dimension des Erzeugnisses eines Schlüssels ist durch `e` beschränkt. -/
theorem keySpan_finrank_le (u : Intrinsic.TensorKey P e) :
    Module.finrank F (tensorSpan u.t) ≤ e :=
  (tensor_rows_finrank u.t u.quad).symm.le.trans u.small

/-- Der Träger eines Tensorschlüssels. -/
def keySupport (u : Intrinsic.TensorKey P e) : Supports P e :=
  ⟨tensorSpan u.t, u.nonzero, keySpan_finrank_le P u, stable_span P u.t u.ht⟩

/-- Der Tensor eines Schlüssels als Element der Schicht seines Trägers. -/
def keyLayer (u : Intrinsic.TensorKey P e) : Layer P (keySupport P u).val :=
  ⟨⟨u.t, (mem_family P (tensorSpan u.t) u.t).mpr
    ⟨u.law, u.quad, u.ht, le_rfl⟩⟩, rfl⟩

/-! ### Die Äquivalenz -/

/-- Tensorschlüssel entsprechen genau den Paaren aus einem zulässigen Träger
und einem Tensor der zugehörigen Schicht. -/
def supportsEquiv (e : ℕ) :
    Intrinsic.TensorKey P e ≃ Σ L : Supports P e, Layer P L.val where
  toFun u := ⟨keySupport P u, keyLayer P u⟩
  invFun v := key P v.1 v.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨L, hL⟩, ⟨⟨t, ht⟩, hs⟩⟩
    -- Der Träger wird durch das Erzeugnis des Tensors ersetzt.
    have h : tensorSpan t = L := hs
    subst h
    rfl

/-- Die Umkehrabbildung ist durch `key` gegeben. -/
theorem supportsEquiv_symm_apply (v : Σ L : Supports P e, Layer P L.val) :
    (supportsEquiv P e).symm v = key P v.1 v.2 :=
  rfl

/-- Der aus Träger und Schicht gebildete Schlüssel ist der ursprüngliche. -/
theorem key_supportsEquiv (u : Intrinsic.TensorKey P e) :
    key P (supportsEquiv P e u).1 (supportsEquiv P e u).2 = u :=
  (supportsEquiv P e).symm_apply_apply u

/-! ### Zerlegung der Tensorsumme -/

/-- Die Tensorsumme ist die Summe über alle zulässigen Träger und alle
Tensoren der jeweiligen Schicht. -/
theorem tensorSum_eq (e : ℕ) [Fintype (Supports P e)] :
    Intrinsic.tensorSum e P =
      ∑ L : Supports P e,
        (let := Fintype.ofFinite (Layer P L.val);
          ∑ t : Layer P L.val, (key P L t).value) := by
  let i₁ : Fintype (Intrinsic.TensorKey P e) :=
    Fintype.ofFinite (Intrinsic.TensorKey P e)
  let i₂ : ∀ L : Supports P e, Fintype (Layer P L.val) :=
    fun L => Fintype.ofFinite (Layer P L.val)
  change (∑ u : Intrinsic.TensorKey P e, u.value) =
    ∑ L : Supports P e, ∑ t : Layer P L.val, (key P L t).value
  calc
    (∑ u : Intrinsic.TensorKey P e, u.value)
        = ∑ v : (Σ L : Supports P e, Layer P L.val), (key P v.1 v.2).value :=
      Fintype.sum_equiv (supportsEquiv P e) _ _
        (fun u => (congrArg Intrinsic.TensorKey.value (key_supportsEquiv P u)).symm)
    _ = ∑ L : Supports P e, ∑ t : Layer P L.val, (key P L t).value :=
      Fintype.sum_sigma
        (fun v : (Σ L : Supports P e, Layer P L.val) => (key P v.1 v.2).value)

end Gruppen2048.Binary.Third.Pairing.Fold
