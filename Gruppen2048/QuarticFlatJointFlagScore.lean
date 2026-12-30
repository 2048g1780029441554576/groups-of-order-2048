module

public import Gruppen2048.QuarticFlatJointScore
public import Gruppen2048.QuarticFlatJointAxisWords
public import Gruppen2048.CubicSupportTable

/-! Combining the two independent factors in the value of one flag. -/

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

def FlagScore (d r k : ℕ) (gs : List ℕ) (c : ℕ) (js : List ℕ) (n : ℕ) :=
  ∀ (g : BasisChange d) (f : Flags g r),
    DualColumns g gs → covecCode f.val.1 = c → Span (Code.coordinates d) (factorSpace f) js →
    flagWeight k f = n

theorem flag_score {c n w : ℕ} {ls} (hl : AltList r ls) (hs : List ℕ)
    (hi : induced r gs js hs = true) (h : ClassScore d r k gs c js n)
    (hw : sympCount r hs ls * n = w) : FlagScore d r k gs c js w := by
  intro g f hg hc hj
  change symp f * radicalSum g f.val.1 f.val.2 k = _
  rw [symp_words hg hj hi hl,h g f hg hc hj,hw]

theorem flag_zero {c : ℕ} {ls} (hl : AltList r ls) (hs : List ℕ)
    (hi : induced r gs js hs = true) (hw : sympCount r hs ls = 0) :
    FlagScore d r k gs c js 0 := by
  intro g f hg _ hj
  rw [flagWeight,symp_words hg hj hi hl,hw,zero_mul]

theorem flag_move (k : ℕ) (hp : ∀ x, g (P x) = P (g x))
    (hc : ∀ x, f'.val.1 (P x) = f.val.1 x)
    (hj : (factorSpace f).map (Code.pulled P).toLinearMap = factorSpace f') :
    flagWeight k f = flagWeight k f' := by
  have hx := factors_move hc hj
  rw [flagWeight,flagWeight,symp_move f f' hp hx]
  apply congrArg (symp f' * ·)
  exact tally_congr fun K => labels_equal (B := 1) hc f.property.2.1 hp (fun _ => rfl) hx

set_option Elab.async false in
#print axioms flag_score
#print axioms flag_move

end Gruppen2048.Binary.Fourth.Flat.Joint
