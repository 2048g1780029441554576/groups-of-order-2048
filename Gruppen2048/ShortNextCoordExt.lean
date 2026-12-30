module
public import Gruppen2048.ShortNextCoordModel

/-! Die Gerade im Koordinatenlemma ist das Urbild von P₄.
Ihr nichttriviales Element kommt als Quadrat oder als Kommutator vor. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext LastPair ThirdSingle Chain
open scoped commutatorElement

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}

def lastLine (f : cocycles φ) : AddSubgroup A where
  carrier := {a | incHom f (.ofAdd a) ∈ series (Ext f) 4}
  zero_mem' := (one_mem (series (Ext f) 4) : (1 : Ext f) ∈ _)
  add_mem' := fun {a b} ha hb => by
    have := (series (Ext f) 4).mul_mem ha hb
    rwa [← map_mul] at this
  neg_mem' := fun {a} ha => by
    have := (series (Ext f) 4).inv_mem ha
    rwa [← map_inv] at this

theorem card_line (f : cocycles φ) (he : series (Ext f) 3 = (Ext.proj f).ker) :
    Nat.card (lastLine f) = Nat.card (series (Ext f) 4) := by
  have sub : series (Ext f) 4 ≤ (Ext.proj f).ker := he ▸ series_antitone (Nat.le_succ 3)
  let e : lastLine f ≃ series (Ext f) 4 := {
    toFun b := ⟨inc f b.val,b.property⟩
    invFun u := ⟨u.val.a,by
      change inc f u.val.a ∈ series (Ext f) 4
      rw [← Ext.mem_ker.mp (sub u.property)]
      exact u.property⟩
    left_inv _ := rfl
    right_inv u := Subtype.ext (Ext.mem_ker.mp (sub u.property)).symm }
  exact Nat.card_congr e

theorem model_of_extension [Finite A] (f : cocycles φ) (he : series (Ext f) 3 = (Ext.proj f).ker)
    (h : Five (Ext f)) (ha : Nat.card A = 8) (hc : Nat.card (series (Ext f) 4) = 2) :
    ∃ μ ν, Nonempty (Model φ μ ν) := by
  have hl := (card_line f he).trans hc
  have inside (a : A) : incHom f (.ofAdd a) ∈ series (Ext f) 3 := he.symm ▸ (show
      incHom f (.ofAdd a) ∈ (Ext.proj f).ker from rfl)
  have dbl (a : A) : a+a ∈ lastLine f := by
    change incHom f (.ofAdd (a+a)) ∈ series (Ext f) 4
    rw [← inc_inc,← pow_two]
    exact sq_mem (inside a)
  have mov (x : Q) (a : A) : φ x a - a ∈ lastLine f := by
    have hm := br_mem (inside a) (sec f x)
    rw [← commutatorElement_inv] at hm
    have hm' := inv_mem hm
    rw [inv_inv,inc_br] at hm'
    exact hm'
  have tors (a : A) (ha : a ∈ lastLine f) : a+a = 0 := by
    have hz := h.last_square (show incHom f (.ofAdd a) ∈ series (Ext f) 4 from ha)
    rw [pow_two,inc_inc] at hz
    exact congrArg Ext.a hz
  refine model_of_line (lastLine f) ha hl dbl mov tors ?_
  intro a ha'
  by_cases hn : a = 0
  · exact .inl ⟨0,by rw [hn,add_zero]⟩
  obtain ⟨u,_,hu⟩ := (Nat.card_eq_two_iff' (0 : lastLine f)).mp hl
  have unique (b : A) (hb : b ∈ lastLine f) (nb : b ≠ 0) : a = b := by
    have x := hu ⟨a,ha'⟩ (fun e => hn (congrArg Subtype.val e))
    have y := hu ⟨b,hb⟩ (fun e => nb (congrArg Subtype.val e))
    exact congrArg Subtype.val (x.trans y.symm)
  by_contra bad
  have small : series (Ext f) 4 = ⊥ := by
    apply (series_succ_eq_bot_iff 3).mpr
    rw [he]
    constructor
    · intro v hv
      have hh : v.a + v.a = 0 := by
        by_contra hh
        exact bad (.inl ⟨v.a,unique _ (dbl _) hh⟩)
      rw [eq_inc f (show v.x = 1 from hv),pow_two,inc_inc,hh]
      rfl
    · intro v hv
      apply Subgroup.mem_center_iff.mpr
      intro g
      have hh : φ g.x v.a - v.a = 0 := by
        by_contra hh
        exact bad (.inr ⟨g.x,v.a,unique _ (mov _ _) hh⟩)
      apply commutatorElement_eq_one_iff_mul_comm.mp
      rw [eq_inc f (show v.x = 1 from hv),inc_br,hh]
      rfl
  have h1 := Subgroup.card_eq_one.mpr small
  omega

#print axioms card_line
#print axioms model_of_extension
end Gruppen2048.Fifth.ShortNextForms
