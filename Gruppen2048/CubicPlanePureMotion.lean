module

public import Gruppen2048.CubicPlaneMass
public import Gruppen2048.CubicTensorSymmetry
public import Gruppen2048.CubicTensorFiber

/-! Ein mit P vertauschender Basiswechsel Q bewegt die geordneten reinen
Daten. Anzahl und Gewicht zu einem Paar von Trägerformen bleiben dabei
erhalten. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Plane

variable {d : ℕ} {P Q : First d}

/-- Das Zurückziehen mit dem inversen Basiswechsel macht das Zurückziehen
rückgängig. -/
theorem pureMove_pull_inv_left (R : First d) (m : Covec d) :
    pullForm R⁻¹ (pullForm R m) = m := by
  apply LinearMap.ext
  intro x
  change m (R.symm ((R⁻¹).symm x)) = m x
  exact congrArg (fun y : Vec d => m y) (LinearEquiv.symm_apply_apply R x)

/-- Das Zurückziehen macht das Zurückziehen mit dem inversen Basiswechsel
rückgängig. -/
theorem pureMove_pull_inv_right (R : First d) (m : Covec d) :
    pullForm R (pullForm R⁻¹ m) = m :=
  pureEq_pull_inj R⁻¹ (pureMove_pull_inv_left R (pullForm R⁻¹ m))

/-- Ein vertauschender Basiswechsel erhält die Fixpunkte von P auf den
Tensoren. -/
theorem pureMove_tensor_fixed (h : P * Q = Q * P) {t : TensorFn d}
    (ht : tensorMove P t = t) :
    tensorMove P (tensorMove Q t) = tensorMove Q t :=
  calc
    tensorMove P (tensorMove Q t) = tensorMove (P * Q) t :=
      (tensorMove_mul P Q t).symm
    _ = tensorMove (Q * P) t :=
      congrArg (fun R : First d => tensorMove R t) h
    _ = tensorMove Q (tensorMove P t) := tensorMove_mul Q P t
    _ = tensorMove Q t :=
      congrArg (fun s : TensorFn d => tensorMove Q s) ht

/-- Die Bewegung reiner Daten durch einen vertauschenden Basiswechsel. -/
noncomputable def pureMove (h : P * Q = Q * P) (a : Pure P) : Pure P where
  l := pullForm Q a.l
  g := pullForm Q a.g
  b := pullForm Q a.b
  hl := pureEq_pull_ne_zero Q a.hl
  hg := pureEq_pull_ne_zero Q a.hg
  ne := fun e => a.ne (pureEq_pull_inj Q e)
  hb := pureEq_pull_ne_zero Q a.hb
  fixed := by
    have hf := pureMove_tensor_fixed h a.fixed
    rw [pureTensor_move Q a.l a.g a.b] at hf
    exact hf

/-- Die Bewegung mit dem inversen Basiswechsel ist linksinvers. -/
theorem pureMove_inv_left (h : P * Q = Q * P) (h' : P * Q⁻¹ = Q⁻¹ * P)
    (a : Pure P) : pureMove h' (pureMove h a) = a :=
  Pure.ext (pureMove_pull_inv_left Q a.l) (pureMove_pull_inv_left Q a.g)
    (pureMove_pull_inv_left Q a.b)

/-- Die Bewegung mit dem inversen Basiswechsel ist rechtsinvers. -/
theorem pureMove_inv_right (h : P * Q = Q * P) (h' : P * Q⁻¹ = Q⁻¹ * P)
    (a : Pure P) : pureMove h (pureMove h' a) = a :=
  Pure.ext (pureMove_pull_inv_right Q a.l) (pureMove_pull_inv_right Q a.g)
    (pureMove_pull_inv_right Q a.b)

/-- Der Index bewegter Daten besteht aus den zurückgezogenen Formen. -/
theorem pureMove_index (h : P * Q = Q * P) {a : Pure P} {l g : Covec d}
    (ha : pureIndex a = (l,g)) :
    pureIndex (pureMove h a) = (pullForm Q l,pullForm Q g) :=
  congrArg (fun p : Covec d × Covec d => (pullForm Q p.1,pullForm Q p.2)) ha

/-- Die inverse Bewegung führt den zurückgezogenen Index zurück. -/
theorem pureMove_index_back (h' : P * Q⁻¹ = Q⁻¹ * P) {a : Pure P}
    {l g : Covec d} (ha : pureIndex a = (pullForm Q l,pullForm Q g)) :
    pureIndex (pureMove h' a) = (l,g) :=
  (pureMove_index h' ha).trans
    (congrArg₂ Prod.mk (pureMove_pull_inv_left Q l) (pureMove_pull_inv_left Q g))

/-- Die Fasern des Index über einem Paar und über dem zurückgezogenen Paar
sind gleichmächtig. -/
noncomputable def pureMoveFiber (h : P * Q = Q * P) (l g : Covec d) :
    {a : Pure P // pureIndex a = (l,g)} ≃
      {a : Pure P // pureIndex a = (pullForm Q l,pullForm Q g)} where
  toFun a := ⟨pureMove h a.val,pureMove_index h a.property⟩
  invFun a := ⟨pureMove (Intrinsic.commutes_inv h) a.val,
    pureMove_index_back (Intrinsic.commutes_inv h) a.property⟩
  left_inv a :=
    Subtype.ext (pureMove_inv_left h (Intrinsic.commutes_inv h) a.val)
  right_inv a :=
    Subtype.ext (pureMove_inv_right h (Intrinsic.commutes_inv h) a.val)

/-- Die Anzahl der reinen Daten ist unter der Bewegung invariant. -/
theorem pureMove_count (h : P * Q = Q * P) (l g : Covec d) :
    pureCount P l g = pureCount P (pullForm Q l) (pullForm Q g) :=
  Nat.card_congr (pureMoveFiber h l g)

/-- Der Tensor der bewegten Daten ist der bewegte Tensor. -/
theorem pureMove_key_tensor (h : P * Q = Q * P) (a : Pure P) :
    (pureMove h a).key.val.t = tensorMove Q a.key.val.t :=
  (pureTensor_move Q a.l a.g a.b).symm

/-- Das Gewicht reiner Daten ist unter der Bewegung invariant. -/
theorem pureMove_mass (h : P * Q = Q * P) (a : Pure P) :
    mass P 0 a.l a.g = mass P 0 (pullForm Q a.l) (pullForm Q a.g) := by
  have h1 := Intrinsic.TensorKey.value_fiber a.key.val
    (by decide : (2 : ℕ) ≤ 6)
  have h2 := Intrinsic.TensorKey.value_fiber (pureMove h a).key.val
    (by decide : (2 : ℕ) ≤ 6)
  have h3 := Intrinsic.fiber_motion h a.key.val.t 2
  rw [pureMove_key_tensor h a] at h2
  exact (Pure.value a).symm.trans
    (h1.trans (h3.trans (h2.symm.trans (Pure.value (pureMove h a)))))

/-- Der Beitrag der reinen Daten zu einem Paar von Trägerformen ist unter
vertauschenden Basiswechseln invariant. -/
theorem pure_amount_move (h : P * Q = Q * P) (l g : Covec d) :
    pureCount P l g * mass P 0 l g =
      pureCount P (pullForm Q l) (pullForm Q g) *
        mass P 0 (pullForm Q l) (pullForm Q g) := by
  rcases isEmpty_or_nonempty {a : Pure P // pureIndex a = (l,g)} with he | hn
  · -- Über einer leeren Faser verschwinden beide Seiten.
    have h0 : pureCount P l g = 0 := by
      unfold pureCount
      exact Nat.card_of_isEmpty
    rw [← pureMove_count h l g,h0]
    simp only [Nat.zero_mul]
  · -- Ein Element der Faser liefert die Gleichheit der Gewichte.
    obtain ⟨⟨a,ha⟩⟩ := hn
    have hl : a.l = l := congrArg Prod.fst ha
    have hg : a.g = g := congrArg Prod.snd ha
    have hm := pureMove_mass h a
    rw [hl,hg] at hm
    exact congrArg₂ (fun m n : ℕ => m * n) (pureMove_count h l g) hm

end Gruppen2048.Binary.Third.Plane
