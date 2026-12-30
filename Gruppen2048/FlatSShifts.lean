module
public import Gruppen2048.FlatSRow

@[expose] public section
namespace Gruppen2048.Flat.S.Row
set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem shifts : ∀ c i, allowed c i = true → ∀ m, has c (Y m) = true →
    allowed c (dest i m) = true ∧
    ∃ x y : Bool, (x = true → lin c = true) ∧ (y = true → mix c = true) ∧
      ∀ a, has c a = true →
      sh i m a = (offset c i a ^^ offset c (dest i m) a ^^ delta c x y a) := by
  decide +kernel

theorem add_delta : ∀ c x y p q a, (delta c x y a ^^ delta c p q a) = delta c (x ^^ p) (y ^^ q) a := by
  intro c x y p q a
  unfold delta
  generalize u0 c a = h
  generalize u1 c a = k
  revert x y p q h k
  decide +kernel

end Gruppen2048.Flat.S.Row
