module

public import Gruppen2048.CubicFoldEncode

/-! Die äußere Bedingung kommt von K. Der tatsächliche Träger L eines
Tensors kann ein echter Unterraum von K sein. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d : ℕ} (P : First d) (L K : Submodule F (Target d))

theorem target_finite (d : ℕ) : Finite (Target d) := by
  have : Finite (Covec d) :=
    Finite.of_injective (fun m : Covec d => (m : Vec d → F)) DFunLike.coe_injective
  exact inferInstanceAs (Finite (Covec d × F))

theorem sub_finite (d : ℕ) : Finite (Submodule F (Target d)) := by
  have := target_finite d
  refine Finite.of_injective
    (fun E : Submodule F (Target d) => (fun x : Target d => x ∈ E)) ?_
  intro A B h
  exact Submodule.ext (fun x => iff_of_eq (congrFun h x))

instance family_finite : Finite (family P L) := by
  have := target_finite d
  have : Finite (TensorFn d) := inferInstanceAs (Finite (Vec d → Target d))
  exact Finite.of_injective _ (Subtype.val_injective (p := fun t => t ∈ family P L))

theorem stable_span (t : TensorFn d) (ht : tensorMove P t = t) :
    Stable (pullPair P) (tensorSpan t) := by
  have h := tensorMove_span P t
  rw [ht] at h
  exact fun x hx => h.ge (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

abbrev Under := {J : Submodule F (Target d) // J ≤ L ∧ Stable (pullPair P) J}
abbrev Layer := {t : family P L // tensorSpan t.val = L}
abbrev Supports (e : ℕ) := {J : Submodule F (Target d) //
  J ≠ ⊥ ∧ Module.finrank F J ≤ e ∧ Stable (pullPair P) J}

instance under_finite : Finite (Under P L) := by
  have := sub_finite d
  unfold Under
  infer_instance

instance supports_finite (e : ℕ) : Finite (Supports P e) := by
  have := sub_finite d
  unfold Supports
  infer_instance

noncomputable def price (k : ℕ) (t : family P L) : ℕ :=
  total (changeCoeffs P 1) (tensorRows t.val) (stable_rows P L t)
    (Plane.planeRestrictions P K).dualAnnihilator k

noncomputable def below (k : ℕ) : ℕ :=
  let := Fintype.ofFinite (family P L)
  ∑ t : family P L, price P L K k t

noncomputable def exactSpan (k : ℕ) : ℕ :=
  let := Fintype.ofFinite (Layer P L)
  ∑ t : Layer P L, price P L K k t.val

noncomputable def pieceCount (e : ℕ) : ℕ :=
  let k := e - Module.finrank F L
  exactSpan P L L k - (if k = 0 then 0 else exactSpan P L L (k-1))

end Gruppen2048.Binary.Third.Pairing.Fold
