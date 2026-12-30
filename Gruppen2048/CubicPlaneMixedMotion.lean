module

public import Gruppen2048.CubicPlaneMass
public import Gruppen2048.CubicTensorSymmetry
public import Gruppen2048.CubicTensorFiber

/-! Ein mit `P` vertauschbarer Basiswechsel `Q` bewegt die geordneten
gemischten Daten von `P`. Daraus folgt die Invarianz des gemischten Beitrags
unter dem gleichzeitigen Zurückziehen beider Trägerformen. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

variable {d : ℕ} {P Q : First d}

/-- Vertauschbare Basiswechsel wirken vertauschbar auf den Linien. -/
theorem mixedMove_comm (h : P * Q = Q * P) (u : Line d) :
    actLine P (actLine Q u) = actLine Q (actLine P u) :=
  (actLine_mul P Q u).symm.trans
    ((congrArg (fun R : First d => actLine R u) h).trans (actLine_mul Q P u))

/-- Der Basiswechsel macht die Wirkung seines Inversen rückgängig. -/
theorem mixedMove_act_inv (Q : First d) (u : Line d) :
    actLine Q (actLine Q⁻¹ u) = u :=
  (actLine_mul Q Q⁻¹ u).symm.trans
    ((congrArg (fun R : First d => actLine R u) (mul_inv_cancel Q)).trans
      (actLine_one u))

/-- Verschiedene Trägerformen bleiben nach der Bewegung verschieden. -/
theorem mixedMove_ne (Q : First d) (a : Mixed P) :
    (actLine Q a.u).l ≠ (actLine Q a.v).l := by
  intro hh
  have hp : pullForm Q a.u.l = pullForm Q a.v.l :=
    (actLine_l Q a.u).symm.trans (hh.trans (actLine_l Q a.v))
  exact a.ne (pureEq_pull_inj Q hp)

/-- Der gemischte Tensor der bewegten Linien ist wieder fest unter `P`. -/
theorem mixedMove_fixed (h : P * Q = Q * P) (a : Mixed P) :
    tensorMove P (mixedTensor (actLine Q a.u).l (actLine Q a.v).l
        (actLine Q a.u).b (actLine Q a.v).b) =
      mixedTensor (actLine Q a.u).l (actLine Q a.v).l
        (actLine Q a.u).b (actLine Q a.v).b := by
  refine (mixed_fixed_actLine P (actLine Q a.u) (actLine Q a.v)
    (mixedMove_ne Q a)).mpr ?_
  rcases (mixed_fixed_actLine P a.u a.v a.ne).mp a.fixed with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact Or.inl
      ⟨(mixedMove_comm h a.u).trans (congrArg (actLine Q) hu),
        (mixedMove_comm h a.v).trans (congrArg (actLine Q) hv)⟩
  · exact Or.inr
      ⟨(mixedMove_comm h a.u).trans (congrArg (actLine Q) hu),
        (mixedMove_comm h a.v).trans (congrArg (actLine Q) hv)⟩

/-- Die Bewegung der gemischten Daten durch einen vertauschbaren
Basiswechsel. -/
noncomputable def mixedMove (h : P * Q = Q * P) (a : Mixed P) : Mixed P where
  u := actLine Q a.u
  v := actLine Q a.v
  ne := mixedMove_ne Q a
  fixed := mixedMove_fixed h a

/-- Die Bewegung ist eine Bijektion; ihr Inverses gehört zu `Q⁻¹`. -/
noncomputable def mixedMoveEquiv (h : P * Q = Q * P) : Mixed P ≃ Mixed P where
  toFun := mixedMove h
  invFun := mixedMove (Intrinsic.commutes_inv h)
  left_inv := fun a =>
    Mixed.ext (actLine_inv_act Q a.u) (actLine_inv_act Q a.v)
  right_inv := fun a =>
    Mixed.ext (mixedMove_act_inv Q a.u) (mixedMove_act_inv Q a.v)

/-- Die Bewegung überführt die Faser über `(l,g)` genau in die Faser über dem
zurückgezogenen Paar. -/
theorem mixedMove_index_iff (h : P * Q = Q * P) (a : Mixed P) (l g : Covec d) :
    mixedIndex (mixedMove h a) = (pullForm Q l,pullForm Q g) ↔
      mixedIndex a = (l,g) := by
  constructor
  · intro he
    have hp : ((actLine Q a.u).l,(actLine Q a.v).l) =
        (pullForm Q l,pullForm Q g) := he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
    have hl : a.u.l = l :=
      pureEq_pull_inj Q ((actLine_l Q a.u).symm.trans h₁)
    have hg : a.v.l = g :=
      pureEq_pull_inj Q ((actLine_l Q a.v).symm.trans h₂)
    exact Prod.ext hl hg
  · intro he
    have hp : (a.u.l,a.v.l) = (l,g) := he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hp
    have hl : (actLine Q a.u).l = pullForm Q l :=
      (actLine_l Q a.u).trans (congrArg (fun m : Covec d => pullForm Q m) h₁)
    have hg : (actLine Q a.v).l = pullForm Q g :=
      (actLine_l Q a.v).trans (congrArg (fun m : Covec d => pullForm Q m) h₂)
    exact Prod.ext hl hg

/-- Die Anzahl der gemischten Daten ist unter der Bewegung invariant. -/
theorem mixedMove_count (h : P * Q = Q * P) (l g : Covec d) :
    mixedCount P l g = mixedCount P (pullForm Q l) (pullForm Q g) := by
  unfold mixedCount
  exact Nat.card_congr
    ((mixedMoveEquiv h).subtypeEquiv
      (fun a => (mixedMove_index_iff h a l g).symm))

/-- Der gemischte Tensor bewegter Linien ist der bewegte gemischte Tensor. -/
theorem mixedMove_tensor (Q : First d) (u v : Line d) :
    mixedTensor (actLine Q u).l (actLine Q v).l (actLine Q u).b (actLine Q v).b =
      tensorMove Q (mixedTensor u.l v.l u.b v.b) := by
  rw [mixedTensor_move Q u.l v.l u.b v.b]
  unfold mixedTensor
  exact congrArg₂ (fun x y : TensorFn d => x + y)
    (actLine_lineTensor Q u) (actLine_lineTensor Q v)

/-- Der Schlüssel der bewegten Daten trägt den bewegten Tensor. -/
theorem mixedMove_key (h : P * Q = Q * P) (a : Mixed P) :
    (mixedMove h a).key.val.t = tensorMove Q a.key.val.t :=
  mixedMove_tensor Q a.u a.v

/-- Der Wert des Schlüssels ist unter der Bewegung invariant. -/
theorem mixedMove_value (h : P * Q = Q * P) (a : Mixed P) :
    a.key.val.value = (mixedMove h a).key.val.value := by
  have h₁ := Intrinsic.TensorKey.value_fiber a.key.val (by decide)
  have h₂ := Intrinsic.TensorKey.value_fiber (mixedMove h a).key.val (by decide)
  have h₃ := Intrinsic.fiber_motion h a.key.val.t 2
  rw [mixedMove_key h a] at h₂
  exact h₁.trans (h₃.trans h₂.symm)

/-- Auf den Trägerformen vorhandener gemischter Daten ist das Gewicht unter
dem Zurückziehen invariant. -/
theorem mixedMove_mass (h : P * Q = Q * P) (a : Mixed P) :
    mass P 1 a.u.l a.v.l =
      mass P 1 (pullForm Q a.u.l) (pullForm Q a.v.l) := by
  have hm : mass P 1 a.u.l a.v.l =
      mass P 1 (actLine Q a.u).l (actLine Q a.v).l :=
    (Mixed.value a).symm.trans
      ((mixedMove_value h a).trans (Mixed.value (mixedMove h a)))
  rw [actLine_l Q a.u,actLine_l Q a.v] at hm
  exact hm

/-- Der gemischte Beitrag eines Paares von Linearformen ist invariant unter
jedem mit `P` vertauschbaren Basiswechsel. -/
theorem mixed_amount_move (h : P * Q = Q * P) (l g : Covec d) :
    mixedCount P l g * mass P 1 l g =
      mixedCount P (pullForm Q l) (pullForm Q g) *
        mass P 1 (pullForm Q l) (pullForm Q g) := by
  rw [← mixedMove_count h l g]
  by_cases hn : Nonempty {a : Mixed P // mixedIndex a = (l,g)}
  · -- Ein Element der Faser liefert die Gleichheit der Gewichte.
    obtain ⟨⟨a,ha⟩⟩ := hn
    have hp : (a.u.l,a.v.l) = (l,g) := ha
    obtain ⟨hl,hg⟩ := Prod.mk.inj hp
    have hm := mixedMove_mass h a
    rw [hl,hg] at hm
    exact congrArg (fun n : ℕ => mixedCount P l g * n) hm
  · -- Über einer leeren Faser verschwinden beide Seiten.
    have hempty : IsEmpty {a : Mixed P // mixedIndex a = (l,g)} :=
      not_nonempty_iff.mp hn
    have hz : mixedCount P l g = 0 := by
      unfold mixedCount
      exact Nat.card_of_isEmpty
    rw [hz,zero_mul,zero_mul]

end Gruppen2048.Binary.Third.Plane
