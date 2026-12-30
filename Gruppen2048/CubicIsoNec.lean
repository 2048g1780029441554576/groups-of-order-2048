module

public import Gruppen2048.CubicShape

/-! Die Basistransformationen eines Isomorphismus erhalten die Wirkung.
Der Unterschied der Faktorensysteme wird durch den Schnittwechsel bestimmt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

open scoped commutatorElement

variable (a : Model u ≃* Model v) (P : Vec d ≃ₗ[F] Vec d)
    (f : M ≃+ N) (w : Vec d → N)
    (hk : ∀ b, a (kernelElt u b) = kernelElt v (f b))
    (ha : ∀ g : Model u, (a g).val = (P g.val.1, f g.val.2 + w g.val.1))

include a w hk ha in
theorem iso_action (x : Vec d) (b : M) :
    f (L.inc (B x (L.proj b))) = K.inc (C (P x) (K.proj (f b))) := by
  have he := map_commutatorElement a (lift u x) (kernelElt u b)
  rw [hk,kernel_comm,kernel_comm,ha] at he
  simp only [lastElt,lift,val_of,hk] at he
  exact kernel_inj v he

include a ha in
theorem iso_factor (x y : Vec d) :
    f (t x y) + w (x+y) = w x + w y + K.inc (C (P x) (K.proj (w y))) + r (P x) (P y) := by
  have he := congrArg (fun g : Model v => g.val.2) (map_mul a (lift u x) (lift u y))
  simp only [ha,val_mul,lift,val_of,extension,map_zero,zero_add] at he
  exact he

include a ha in
theorem iso_zero : w 0 = 0 := by
  have he := congrArg Prod.snd (ha 1)
  simp only [map_one,val_one,map_zero,zero_add] at he
  exact he.symm

end Gruppen2048.Binary.Third.Layers.Model
