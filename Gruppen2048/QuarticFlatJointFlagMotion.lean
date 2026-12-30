module

public import Gruppen2048.QuarticFlatJointFlagKeys
public import Gruppen2048.QuarticFlatJointFlagScore

/-! Transporting a flag by a certified permutation of the factor subspaces. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Incidence

variable {d r k : ℕ} {g P : BasisChange d} {C C' : Covec d} {X X' : Floor d r}
    {K K' B : BasisChange k} {M M' : Marks d k} {Q Q' : Rows d k}

open Third.Pairing

variable {i : Fin d} {z : ℕ} {gs as : List ℕ}

variable {m : ℕ} {ps : Places} {f f' : Flags g r} {js js' : List ℕ}
    {J J' : Submodule F (Covec d)}

variable {ls : List (List ℕ)} {a b : ℕ}

theorem move_flag (f : Flags g r) (hp : ∀ x, g (P x) = P (g x)) :
    ∃ f' : Flags g r, f'.val.1 = pullForm P f.val.1 ∧
      factorSpace f' = (factorSpace f).map (Code.pulled P).toLinearMap := by
  let C := pullForm P f.val.1
  let J := (factorSpace f).map (Code.pulled P).toLinearMap
  have hc : C ≠ 0 := (map_ne_zero_iff (Code.pulled P) (Code.pulled P).injective).mpr f.property.1
  have he (x) : C (P x) = f.val.1 x := congrArg f.val.1 (P.symm_apply_apply x)
  have hg (x) : C (g x) = C x := by
    obtain ⟨x,rfl⟩ := P.surjective x
    rw [hp,he,he,f.property.2.1]
  have hr : Module.finrank F J = r :=
    (Submodule.equivMapOfInjective _ (Code.pulled P).injective _).finrank_eq.symm.trans (factors_rank f)
  refine flag_exists hc hg hr ?_
  rintro _ ⟨l,hl,rfl⟩
  have hpg : P * g = g * P := (LinearEquiv.ext hp : g * P = P * g).symm
  exact ⟨_,factors_stable f l hl,(Gruppen2048.Chain.Many.pull_commute hpg l).symm⟩

abbrev PlaneMove := List ℕ × List ℕ

def goodPlaneMove (d r : ℕ) (gs : List ℕ) (ls : List (List ℕ)) (u : PlaneMove) :=
  central d gs u.1 && (List.range ls.length).all fun j =>
    decide (u.2[j]! < ls.length) && sends d r u.1 ls[j]! ls[u.2[j]!]!

def moveIndex (d : ℕ) (u : PlaneMove) (z : ℕ) :=
  applyBits u.1 (z % 2^d) + 2^d * u.2[z / 2^d]!

theorem flag_motion (h : Catalog d r ls) (hg : DualColumns g gs) (k : ℕ)
    {u : PlaneMove} (hu : goodPlaneMove d r gs ls u = true) (hz : FlagWord ls f z) :
    ∃ f' : Flags g r, FlagWord ls f' (moveIndex d u z) ∧ flagWeight k f' = flagWeight k f := by
  rw [goodPlaneMove,Bool.and_eq_true] at hu
  obtain ⟨P,hp,hpg⟩ := central_ok (encodes_dual hg) hu.1
  obtain ⟨f',hc,hj⟩ := move_flag f hpg
  have hh := List.all_eq_true.mp hu.2 _ (List.mem_range.mpr hz.2.1)
  rw [Bool.and_eq_true,decide_eq_true_iff] at hh
  have hJ := h.entry hh.1
  have he := (sends_iff (dual_ok hp) (FlagWord.span h hz) hJ.1 (factors_rank f) hJ.2.1).mp hh.2
  have ha (x) : f'.val.1 (P x) = f.val.1 x := by
    rw [hc]
    exact congrArg f.val.1 (P.symm_apply_apply x)
  refine ⟨f',?_,(flag_move k hpg ha hj.symm).symm⟩
  have hb := applyBits_lt hp.2.1 (z % 2^d)
  rw [FlagWord,moveIndex,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hb,zero_add]
  refine ⟨?_,hh.1,he.symm.trans hj.symm⟩
  apply unpack_inj (covec_bound _) hb
  have hh' : unpack d (z % 2^d) = Code.coordinates d f.val.1 := by
    rw [← hz.1]
    exact funext (covec_unpack _)
  rw [dual_act (dual_ok hp) hh',hc]
  exact funext (covec_unpack _)

end Gruppen2048.Binary.Fourth.Flat.Joint
