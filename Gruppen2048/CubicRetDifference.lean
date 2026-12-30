module

public import Gruppen2048.CubicDual
public import Gruppen2048.CubicShear

/-! Eine andere Spaltung des Zweitorsionsanteils unterscheidet sich auf
diesem Anteil um eine lineare Abbildung aus der mittleren Schicht. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers

variable {M : Type} [AddCommGroup M] {e h : ℕ} {L : Layers M e h}

structure Splits (L : Layers M e h) (k : M → Vec h) : Prop where
  zero : k 0 = 0
  inc : ∀ z, k (L.inc z) = z
  add : ∀ a b, a+a=0 → b+b=0 → k (a+b) = k a + k b

variable {k : M → Vec h}

theorem Splits.add_inc (hk : L.Splits k) (a : M) (z : Vec h) (ha : a+a=0) :
    k (a + L.inc z) = k a + z := by
  rw [hk.add a _ ha (L.inc_twice _),hk.inc]

theorem Splits.difference (hk : L.Splits k) (f : M ≃+ M) (Z : Vec h ≃ₗ[F] Vec h)
    (hi : ∀ z, f (L.inc z) = L.inc (Z z)) :
    ∃ U : Vec e →ₗ[F] Vec h, ∀ a, a+a=0 → k (f a) = Z (k a) + U (L.proj a) := by
  obtain ⟨J,hj⟩ := dual_pseudoinverse L.square
  let P := LinearMap.id - J.comp L.square
  have hp (v : Vec e) : L.square (P v) = 0 := by
    change L.square (v - J (L.square v)) = 0
    rw [map_sub,hj,sub_self]
  choose r hr using L.surj
  let g (a : M) := k (f a) - Z (k a)
  have he (a : M) (hs : L.square (L.proj a) = 0) : a+a = 0 := by
    rw [← L.dbl,hs,map_zero]
  have hr' (v : Vec e) : r (P v) + r (P v) = 0 :=
    he _ (by rw [hr,hp])
  have hg (a b : M) (ha : a+a=0) (hb : b+b=0) : g (a+b) = g a + g b := by
    have hh (x : M) (hx : x+x=0) : f x + f x = 0 := by rw [← map_add,hx,map_zero]
    unfold g
    rw [map_add,hk.add _ _ (hh a ha) (hh b hb),hk.add a b ha hb,map_add]
    abel
  have same (a b : M) (hb : b+b=0) (hab : L.proj a = L.proj b) : g a = g b := by
    obtain ⟨z,hz⟩ := (L.exact (a-b)).mp (by rw [map_sub,hab,sub_self])
    have ha : a = L.inc z + b := by rw [hz,sub_add_cancel]
    have hz' : g (L.inc z) = 0 := by unfold g; rw [hi,hk.inc,hk.inc,sub_self]
    rw [ha,hg _ _ (L.inc_twice _) hb,hz',zero_add]
  have hadd (x y : Vec e) : g (r (P (x+y))) = g (r (P x)) + g (r (P y)) := by
    rw [← hg _ _ (hr' x) (hr' y)]
    apply same
    · rw [add_add_add_comm,hr',hr',zero_add]
    · rw [map_add,hr,map_add,hr,hr]
  obtain ⟨U,hU⟩ := linear_of_additive (fun x => g (r (P x))) hadd
  refine ⟨U,fun a ha => ?_⟩
  have hpa : P (L.proj a) = L.proj a := by
    have hh : L.square (L.proj a) = 0 := L.inj (by rw [L.dbl,ha,map_zero])
    change L.proj a - J (L.square (L.proj a)) = _
    rw [hh,map_zero,sub_zero]
  rw [hU,hpa,same _ a ha (hr _)]
  unfold g
  abel

end Gruppen2048.Binary.Third.Layers
