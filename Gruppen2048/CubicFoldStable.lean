module

public import Gruppen2048.CubicFoldAtMost
public import Gruppen2048.CubicFoldMotion
public import Gruppen2048.CubicFoldSub

/-! Die Zahl aller möglichen Träger wird aus der Wirkung auf dem
direkten Produkt der Linearformen und des Skalarraums berechnet. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d e : ℕ} {P : First d} {gs : List ℕ}

def targetColumns (d : ℕ) (gs : List ℕ) :=
  (List.range (d+1)).map fun j => actTarget d gs (2^j) % 2^(d+1)

theorem targetColumns_ok (hg : DualColumns P gs) :
    Represents (targetCodec d) (pullPair P) (targetColumns d gs) := by
  refine ⟨by simp [targetColumns],?_,?_⟩
  · intro w hw
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro p
    have hu : unpack (d+1) (2^p.val) =
        targetMap d ((targetCodec d).symm (unit p)) :=
      (deltaWords_unpack_pow p).trans ((targetCodec d).apply_symm_apply _).symm
    rw [targetColumns,map_bang _ (show p.val < (List.range (d+1)).length by simpa using p.isLt),
      List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using p.isLt),Option.getD_some,
      List.getElem_range,mod_unpacked]
    exact (actTarget_ok hg hu).symm

theorem pull_injective (P : First d) : Function.Injective (pullPair P) :=
  Function.LeftInverse.injective (motion_pull_inv P)

def supportCount (d e : ℕ) (gs : List ℕ) :=
  stableCount (d+1) (min e (d+1)) (targetColumns d gs) - 1

abbrev ShortList (P : First d) (e : ℕ) :=
  AtMost (pullPair P) (min e (d+1))

theorem target_dim (d : ℕ) : Module.finrank F (Target d) = d+1 :=
  (targetCodec d).finrank_eq.trans (finrank_vec_frames _)

noncomputable def splitSupport (P : First d) (e : ℕ) :
    Option (Supports P e) ≃ ShortList P e := by
  classical
  have : Module.Finite F (Target d) := carrier_target_finite d
  let f : Option (Supports P e) → ShortList P e
    | none => ⟨⊥,fun x hx => by rw [(Submodule.mem_bot F).mp hx,map_zero]; exact Submodule.zero_mem _,
        by simp⟩
    | some L => ⟨L.val,L.property.2.2,le_min L.property.2.1
        (L.val.finrank_le.trans_eq (target_dim d))⟩
  have hf : Function.Injective f := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (b.property.1 (congrArg Subtype.val h.symm)).elim
    · exact (a.property.1 (congrArg Subtype.val h)).elim
    · exact congrArg some (Subtype.ext (congrArg (fun z : ShortList P e => z.val) h))
  have hs : Function.Surjective f := by
    intro L
    by_cases h : L.val = ⊥
    · exact ⟨none,Subtype.ext h.symm⟩
    · exact ⟨some ⟨L.val,h,L.property.2.trans (min_le_left _ _),L.property.1⟩,rfl⟩
  exact Equiv.ofBijective f ⟨hf,hs⟩

theorem supportCount_eq (hg : DualColumns P gs) (he : min e (d+1) ≤ 5) :
    supportCount d e gs = Nat.card (Supports P e) := by
  have : Module.Finite F (Target d) := carrier_target_finite d
  let := Fintype.ofFinite (Supports P e)
  rw [supportCount,stableCount_eq _ _ (pull_injective P) (targetColumns_ok hg) he,
    ← Nat.card_congr (splitSupport P e),Nat.card_eq_fintype_card,
    Fintype.card_option,Nat.add_sub_cancel,Nat.card_eq_fintype_card]

end Gruppen2048.Binary.Third.Pairing.Fold
