module
public import Gruppen2048.FlatLStandard

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem dual_of {f : X → Bool} (h : ∀ x y, f (x+y) = (f x ^^ f y)) :
    ∃ l : Dual, ∀ x, bool (l x) = f x := by
  have hz : f 0 = false := by simpa using h 0 0
  let l : Dual := {
    toFun := fun x => field (f x)
    map_add' := by
      intro x y
      apply bool_inj
      rw [bool_add,to_bool,to_bool,to_bool,h]
    map_smul' := by
      intro r x
      rcases casesF r with rfl|rfl <;> simp [hz,field] }
  exact ⟨l,fun x => to_bool _⟩

variable {s : Node} {a : Data 4}

theorem fit_coords (hf : Full s a) (k : D) (hk : k.val < rank (row s)) :
    ∃ l : Dual, ∀ x, bool (l x) = tagCoord s k (a.t x) := by
  apply dual_of
  intro x y
  obtain ⟨u,hu⟩ := (has_std _ _).mp ((hf _).mp ⟨x,rfl⟩)
  obtain ⟨v,hv⟩ := (has_std _ _).mp ((hf _).mp ⟨y,rfl⟩)
  have he : add (std s u) (std s v) = std s (u+v) := ((standard s a.q).ht.plus u v).symm
  rw [a.ht.plus,← hu,← hv,he,get_bit _ _ hk,get_bit _ _ hk,get_bit _ _ hk,Pi.add_apply,bool_add]

theorem basis_aux (hf : Full s a) (n : ℕ) (hn : n ≤ rank (row s)) :
    ∃ L : Lin4, ∀ i : D, i.val < n → ∀ x, tagCoord s i (a.t (L x)) = bool (x i) := by
  induction n with
  | zero => exact ⟨LinearEquiv.refl _ _,by simp⟩
  | succ n ih =>
    have h3 := (start_ok (row s)).2.2.2
    let k : D := ⟨n,by omega⟩
    obtain ⟨L,hL⟩ := ih (by omega)
    obtain ⟨f,hf'⟩ := fit_coords hf k hn
    obtain ⟨w,hw⟩ := (hf _).mpr ((has_std _ _).mpr ⟨unit k,rfl⟩)
    have hz (i : D) (hi : i.val < k.val) : L.symm w i = 0 := by
      have hne : i ≠ k := ne_of_lt hi
      apply bool_inj
      rw [← hL i hi,L.apply_symm_apply,hw,get_bit _ _ (lt_trans hi hn)]
      simp [unit,Ne.symm hne]
    have hone : pre f L (L.symm w) = 1 := by
      change f (L (L.symm w)) = 1
      apply bool_inj
      rw [L.apply_symm_apply,hf',hw,get_bit s k hn]
      simp [unit]
    obtain ⟨M,hM,he⟩ := choose_basis k (pre f L) _ hz hone
    refine ⟨M.trans L,fun i hi x => ?_⟩
    change tagCoord s i (a.t (L (M x))) = bool (x i)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · rw [hL i h,hM i h]
    have hk : i = k := Fin.ext h
    rw [hk,← hf']
    exact congrArg bool (he x)

theorem basis (hf : Full s a) : ∃ L : Lin4, ∀ x, std s x = a.t (L x) := by
  obtain ⟨L,hL⟩ := basis_aux hf (rank (row s)) le_rfl
  refine ⟨L,fun x => ?_⟩
  have hh : has s (a.t (L x)) = true := (hf _).mp ⟨_,rfl⟩
  rw [std,← inv_ok s _ hh]
  apply same_tab
  intro k hk
  rw [pbit _ _ (lt_of_lt_of_le hk (start_ok _).2.2.2)]
  exact (hL k hk x).symm

theorem to_standard (a : Data 4) : ∃ s q, Nonempty ((standard s q).M ≃* a.M) := by
  obtain ⟨s,hi,hf⟩ := full_node a
  obtain ⟨L,hL⟩ := basis hf
  obtain ⟨q,hq⟩ := pull_Q a.q L
  exact ⟨s,q,Data.linear_iso ⟨hi,L,hL,hq⟩⟩

end Gruppen2048.Flat.L
