module
public import Gruppen2048.FlatSPull

@[expose] public section
namespace Gruppen2048.Flat.S

open Binary Mask
set_option maxHeartbeats 80000000
set_option Elab.async false
set_option maxRecDepth 8192

theorem test_shear (i : D) : TestShear i := by
  fin_cases i
  · exact test₀
  all_goals decide +kernel

theorem pull_shear {i j : D} (h : i ≠ j) (x : X) :
    pullWord (shear 5 i.val j.val) (mon x) = mon (transv i j h x) := by
  let f (k : D) := bool (x k)
  have he : mon (transv i j h x) = mons (shearBits i j f) := by
    have hh (k : D) : bool (transv i j h x k) = shearBits i j f k := by
      rw [transv_apply,bool_add]
      by_cases hk : i = k <;> simp [hk,shearBits,f,bool]
    funext k
    unfold mon mons
    rw [hh,hh]
  rw [he]
  change pullWord _ (mons f) = _
  rw [← packed f]
  exact funext (test_shear i j h _)

end Gruppen2048.Flat.S
