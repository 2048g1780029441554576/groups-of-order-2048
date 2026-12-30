module

public import Gruppen2048.QuarticFlatIncSelect

/-! Reindex fixed characters and canonical marks by the word filters. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Incidence

open Third Third.Pairing

variable {d m : ℕ} {P : BasisChange d} {g : List ℕ} {ps : Places}
    {C n : Covec d}

theorem filtered (d : ℕ) (p : ℕ → Bool) (w : ℕ → ℕ) :
    (((List.range (2^d)).filter p).map w).sum =
      tally fun a : {x : Covec d // p (covecCode x) = true} => w (covecCode a.val) := by
  let f (i : ℕ) := if p i then w i else 0
  rw [map_filter_sum,← tally_if (fun x : Covec d => p (covecCode x) = true)
    (fun x => w (covecCode x))]
  have hh := tally_equiv (covecEquiv d) (fun x => f (covecCode x)) (fun i => f i.val) (fun _ => rfl)
  change ((List.range (2^d)).map f).sum = tally (fun x : Covec d => f (covecCode x))
  rw [hh]
  unfold tally
  rw [Subsingleton.elim (Fintype.ofFinite (Fin (2^d))) (inferInstance : Fintype (Fin (2^d))),
    Fin.sum_univ_eq_sum_range,sum_range_list]

def charCode (g : List ℕ) (c : ℕ) := c != 0 && applyBits g c == c

def charEquiv (h : DualColumns P g) :
    Character P ≃ {x : Covec d // charCode g (covecCode x) = true} := by
  have he (x : Covec d) : charCode g (covecCode x) = true ↔ x ≠ 0 ∧ pullForm P x = x := by
    rw [charCode,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,h.apply,ne_eq,validPair_code_zero,
      validPair_code_eq]
  exact ⟨fun x => ⟨_,(he _).mpr x.property⟩,fun x => ⟨_,(he _).mp x.property⟩,
    fun _ => rfl,fun _ => rfl⟩

def extraEquiv (h : DualColumns P g) (c : Character P) :
    Extra P c.val ≃ {x : Covec d // validPair g (covecCode c.val) (covecCode x) = true} where
  toFun t := ⟨t.val.val.val,(validPair_iff h.apply _ _).mpr
    ⟨t.property,chosen_ne c t.val,t.val.property,c.property.2,t.val.val.property⟩⟩
  invFun x :=
    let hx := (validPair_iff h.apply _ _).mp x.property
    ⟨⟨⟨x.val,hx.2.2.2.2⟩,hx.2.2.1⟩,hx.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem row_eq (hp : GoodPlaces d m ps) (hg : DualColumns P g) (c : Character P) :
    tally (fun t : Mark P c.val => tally (fun J : Plane (drift P) =>
      upperSum c t J + lowerSum c t J)) = row d m ps g (covecCode c.val) * 8 := by
  rw [char_total,row]
  dsimp only
  rw [large_eq hp hg,← covec_zero d,high_eq hp hg,filtered]
  congr 2
  exact tally_equiv (extraEquiv hg c) _ _ fun t => (pair_eq_terms hp hg c.val t.val.val.val).symm

theorem total_mass (hp : GoodPlaces d m ps) (hg : DualColumns P g) :
    Packet.total P = mass d m ps g * 8 := by
  rw [total_sum,mass,filtered,← tally_mul]
  exact tally_equiv (charEquiv hg) _ _ (row_eq hp hg)

end Gruppen2048.Binary.Fourth.Flat.Incidence
