module

public import Gruppen2048.QuarticFlatJointKeySplit
public import Gruppen2048.QuarticFlatReduction

/-! Combining the two alternating ranks and the outer conjugacy classes. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing

variable {d m e r k i j c a b n : ℕ} {gs js as xs ys vs ws : List ℕ}
    {ps : Places} {pos neg : List TestWord}

theorem Batch.append (h : Batch d m r k ps gs c js as pos neg xs vs)
    (g : Batch d m r k ps gs c js as pos neg ys ws) :
    Batch d m r k ps gs c js as pos neg (xs ++ ys) (vs ++ ws) :=
  join h g

def PointScore (d e : ℕ) (gs : List ℕ) (n : ℕ) :=
  ∀ (g : BasisChange d), DualColumns g gs → Code.points e g = n

def multiple (r k : ℕ) := 2^(r*k) * frames k k * 2^k

theorem point_score (h : e ≤ 5) (hi : e = 2+i) (hj : e = 4+j)
    (ha : FlagSum d 2 i gs a) (hb : FlagSum d 4 j gs b)
    (hn : a / multiple 2 i + b / multiple 4 j = n) : PointScore d e gs n := by
  intro g hg
  rw [points g h hi hj,mass_flags,mass_flags,ha g hg,hb g hg,
    multiplicity,multiplicity,basis_count,basis_count]
  exact hn

theorem sum_points {ms : List (List ℕ)} (hm : ∀ a ∈ ms, GoodMatrix d a)
    (h : List.Forall₂ (PointScore d e) ms vs) :
    ((representatives d ms ws).map (fun p => p.2 * Code.points e ((Code.contra d).symm p.1))).sum =
      massDot ws vs := by
  rw [representatives,List.map_map]
  induction h generalizing ws with
  | nil => cases ws <;> rfl
  | @cons a v ms vs hx _ ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have hv := hx _ (Code.dual_columns (decode_encodes (hm a List.mem_cons_self)))
      rw [List.zip_cons_cons,List.map_cons,List.sum_cons,massDot,
        ih (ws := ws) (fun a h => hm a (List.mem_cons_of_mem _ h))]
      exact congrArg (fun x => w * x + massDot ws vs) hv

theorem classes_count {ms : List (List ℕ)}
    (hr : ClassList (representatives d ms ws)) (hm : ∀ a ∈ ms, GoodMatrix d a)
    (h : List.Forall₂ (PointScore d e) ms vs) (hp : 0 < frames d d)
    (hn : massDot ws vs / frames d d = n) : Nat.card (Code.Classes d e) = n := by
  rw [← hn,← sum_points hm h,Code.dual_weight e hr,Nat.mul_div_cancel _ hp]

set_option Elab.async false
#print axioms point_score
#print axioms classes_count

end Gruppen2048.Binary.Fourth.Flat.Joint
