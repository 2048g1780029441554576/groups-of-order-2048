module

public import Gruppen2048.LayerRootAction

/-! Drop the unused coordinates from the lists of changes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Wide.Three Third.Support Orb

variable {r n e : ℕ} {s : Family (r+n) e} {cs : List (List ℕ)}

def shortOk (r n : ℕ) (x : PQ) :=
  decide (GoodMatrix r (x.1.take r)) &&
    decide (x.1 = Three.columns r n (x.1.take r) (units n) 0)

theorem short (hc : Table2 (crossMap s) cs) (hu : Upper (r := r) (n := n) s)
    (M : List PQ) (hg : M.all (good (r+n) e cs) = true) (hs : M.all (shortOk r n) = true)
    (hn : (M.map Prod.fst).Nodup)
    (hb : Nat.card (Third.Wide.parent s) ≤ M.length * (frames n n * 2^(r*n))) :
    Action s M := by
  let := finite_basis r
  have H (x) (hx : x ∈ M) := change_ok hc (List.all_eq_true.mp hg x hx)
  have ex (i : Fin M.length) :
      ∃ a : TopGroup (r := r) (n := n) s,
        pick (r+n) (M.get i).1 = block (coords r n) a.val 1 0 := by
    have hh := List.all_eq_true.mp hs _ (M.get_mem i)
    simp only [shortOk,Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨a,ha⟩ := exists_basis hh.1
    have ht : Encodes (block (coords r n) a 1 0) (M.get i).1 := by
      conv_rhs => rw [hh.2]
      exact rep_columns (u := fun _ : Unit => a) (i := ()) ha
    have hp : block (coords r n) a 1 0 ∈ Third.Wide.parent s := by
      rw [← pick_eq ht]
      exact (middle_match_iff _ _ _).mpr ⟨_,(H _ (M.get_mem i)).quad_eq⟩
    exact ⟨⟨a,hp⟩,pick_eq ht⟩
  choose A hA using ex
  have hi : Function.Injective A := by
    intro i j he
    have hh := (H _ (M.get_mem i)).p
    have hk : pick (r+n) (M.get i).1 = pick (r+n) (M.get j).1 := by rw [hA,he,hA]
    rw [hk] at hh
    have hx := enc_unique hh (H _ (M.get_mem j)).p
    have he' := List.nodup_iff_injective_get.mp hn
      (a₁ := (⟨i.val,by simpa using i.isLt⟩ : Fin (M.map Prod.fst).length))
      (a₂ := (⟨j.val,by simpa using j.isLt⟩ : Fin (M.map Prod.fst).length))
      (by simpa using hx)
    exact Fin.ext (congrArg (@Fin.val (M.map Prod.fst).length) he')
  have hp := block_data hu (hb.trans (Nat.mul_le_mul_right _ (by
    simpa using Nat.card_le_card_of_injective A hi)))
  have ht : Nat.card (TopGroup (r := r) (n := n) s) ≤ Nat.card (Fin M.length) := by
    rw [Nat.card_fin]
    have hn' : 0 < frames n n * 2^(r*n) := by
      rw [← lower_card]
      let := finite_basis n
      exact Nat.card_pos
    exact Nat.le_of_mul_le_mul_right ((top_card_le hu).trans hb) hn'
  refine ⟨H,fun P hP => ?_⟩
  obtain ⟨a,ha⟩ := (hp.iff P).mp hP
  obtain ⟨i,rfl⟩ := saturate A hi ht a
  refine ⟨_,M.get_mem i,?_⟩
  rw [hA]
  have he (v) : (coords r n (P v)).1 = (coords r n (block (coords r n) (A i).val 1 0 v)).1 := by
    rw [ha,block_apply]
  constructor
  · intro h X Y Q Z hy
    exact Supported.admits (E := coords r n) (by rw [hy]; exact hu) he
  · intro h k a b hy
    exact Supported.link (E := coords r n) (by rw [hy]; exact hu) he

#print axioms short

end Gruppen2048.Binary.Fourth.Layer.Root
