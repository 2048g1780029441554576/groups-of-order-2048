module
public import Gruppen2048.ShortNextCoordExt
public import Gruppen2048.FifthProfile

/-! Jede Gruppe mit |P₃| = 8, |P₄| = 2 und P₅ = 1 hat über ihrem
Quotienten nach P₃ das für die symbolische Vorprüfung benötigte Modell. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext LastPair ThirdSingle Chain

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {G Q : Type} [Group G] [Group Q]

theorem over_quotient [Finite G] (h : Five G) (h3 : Nat.card (series G 3) = 8)
    (h4 : Nat.card (series G 4) = 2) (j : Q ≃* G ⧸ series G 3) :
    ∃ (A : Type) (_ : AddCommGroup A) (φ : Q →* AddAut A) (μ ν : A →+ ZMod 2)
      (f : cocycles φ), Nonempty (Model φ μ ν) ∧ series (Ext f) 3 = (Ext.proj f).ker ∧
        Nonempty (Ext f ≃* G) := by
  have hn : ∀ a ∈ series G 3, ∀ b ∈ series G 3, Commute a b :=
    fun a ha b hb => h.commutative (series_antitone (Nat.le_succ 2) ha)
      (series_antitone (Nat.le_succ 2) hb)
  letI : CommGroup (series G 3) :=
    { (inferInstance : Group (series G 3)) with
      mul_comm := fun a b => Subtype.ext (hn a a.property b b.property).eq }
  let A := Additive (series G 3)
  let i : Multiplicative A ≃* series G 3 := MulEquiv.refl _
  obtain ⟨φ,f,e,hk,_⟩ := exists_ext (A := A) (series G 3) hn i j
  have he : series (Ext f) 3 = (Ext.proj f).ker := by
    apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [hk,series_iso]
  have hc : Nat.card (series (Ext f) 4) = 2 := by
    rw [Nat.card_congr ((series (Ext f) 4).equivMapOfInjective e.toMonoidHom
      e.injective).toEquiv,series_iso,h4]
  obtain ⟨μ,ν,M⟩ := model_of_extension f he (good_iso h e.symm) h3 hc
  exact ⟨A,inferInstance,φ,μ,ν,f,M,he,⟨e⟩⟩

theorem profile_tail (a : Law 2048) {d e k : ℕ} (h : profile (isoType a) = [d,e,k,2,1]) :
    Five (Carrier a) ∧ Nat.card (series (Carrier a) 3) = 8 ∧
      Nat.card (series (Carrier a) 4) = 2 := by
  have hh : height (isoType a) = 5 := by rw [← profile_length,h]; rfl
  have h5 : weight (isoType a) 5 = 0 := by rw [← hh]; exact weight_height _
  have h3 := layer_of_profile h 3 (by simp)
  have h4 := layer_of_profile h 4 (by simp)
  have h43 := weight_antitone (isoType a) (Nat.le_succ 3)
  simp only [layer,List.getElem_cons_zero,List.getElem_cons_succ,zero_add,Nat.reduceAdd,
    Nat.succ_eq_add_one] at h3 h4 h43
  have w4 : weight (isoType a) 4 = 1 := by omega
  have w3 : weight (isoType a) 3 = 3 := by omega
  refine ⟨⟨(weight_zero_iff a 5).mp h5⟩,?_,?_⟩
  · rw [order_series,w3]
    decide +kernel
  · rw [order_series,w4,pow_one]

#print axioms over_quotient
#print axioms profile_tail
end Gruppen2048.Fifth.ShortNextForms
