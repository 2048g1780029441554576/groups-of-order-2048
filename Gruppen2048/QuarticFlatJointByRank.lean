module

public import Gruppen2048.QuarticFlatJointCollect

/-! Burnside numerators at a prescribed alternating rank. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d e r k i j a b : ℕ} {ms : List (List ℕ)} {vs ws : List ℕ}
    {xs : List (BasisChange d × ℕ)}

noncomputable def numerator (r k : ℕ) (xs : List (BasisChange d × ℕ)) :=
  (xs.map (fun p => p.2 * (tally (flagWeight (r := r) (g := (Code.contra d).symm p.1) k) /
    multiplicity r k))).sum

theorem numerator_eq (hm : ∀ a ∈ ms, GoodMatrix d a)
    (h : List.Forall₂ (FlagSum d r k) ms vs) :
    numerator r k (representatives d ms ws) = massDot ws (vs.map (· / multiple r k)) := by
  rw [numerator,representatives,List.map_map]
  induction h generalizing ws with
  | nil => cases ws <;> rfl
  | @cons a v ms vs hx _ ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have hv := hx _ (Code.dual_columns (decode_encodes (hm a List.mem_cons_self)))
      rw [List.zip_cons_cons,List.map_cons,List.sum_cons,List.map_cons,massDot,
        ih (ws := ws) (fun a h => hm a (List.mem_cons_of_mem _ h))]
      change w * (tally (flagWeight (r := r) (g := (Code.contra d).symm (decode d a)) k) /
        multiplicity r k) + _ = _
      rw [hv,multiplicity,basis_count,multiple]

theorem rank_numerator (hm : ∀ a ∈ ms, GoodMatrix d a)
    (h : List.Forall₂ (FlagSum d r k) ms vs)
    (hn : massDot ws (vs.map (· / multiple r k)) = a * frames d d) :
    numerator r k (representatives d ms ws) = a * frames d d :=
  (numerator_eq hm h).trans hn

theorem numerator_add (h : e ≤ 5) (hi : e = 2+i) (hj : e = 4+j) :
    (xs.map (fun p => p.2 * Code.points e ((Code.contra d).symm p.1))).sum =
      numerator 2 i xs + numerator 4 j xs := by
  unfold numerator
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,points _ h hi hj,mass_flags,mass_flags,Nat.mul_add]
    exact Nat.add_add_add_comm _ _ _ _

theorem classes_split (h : e ≤ 5) (hi : e = 2+i) (hj : e = 4+j)
    (hr : ClassList xs) (hp : 0 < frames d d)
    (ha : numerator 2 i xs = a * frames d d)
    (hb : numerator 4 j xs = b * frames d d) : Nat.card (Code.Classes d e) = a+b := by
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [← Code.dual_weight e hr,numerator_add h hi hj,ha,hb,Nat.add_mul]

set_option Elab.async false
#print axioms rank_numerator
#print axioms classes_split

end Gruppen2048.Binary.Fourth.Flat.Joint
