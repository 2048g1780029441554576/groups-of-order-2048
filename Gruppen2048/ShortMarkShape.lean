module
public import Gruppen2048.ShortMarkTransport

/-! Rückrichtung von der Klasse zu einem echten Typ der verlangten Faser. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC Ext LastPair ThirdSingle Chain
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}
  {xs cs : List Q} {μ ν : A →+ ZMod 2} {r : Code}

abbrev target := [3,3,2,2,1]

theorem quotient_ext (f : cocycles φ) (hf : Exact3 f) :
    Nonempty ((Ext f ⧸ series (Ext f) 3) ≃* Q) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq hf).trans
    (QuotientGroup.quotientKerEquivOfSurjective (proj f) (fun x => ⟨sec f x,rfl⟩))⟩

theorem shape_ext [Finite Q] (hq : HasShape Q [3,3,2]) (ha : Nat.card A = 8)
    (base : ShortNextRank.Base xs cs) (T : ShortNextRank.Flags φ μ ν)
    (z : ZMod 2 →+ A) (hz : Function.Injective z)
    (hk : ∀ a, μ a = 0 ∧ ν a = 0 ↔ ∃ b, z b = a)
    (f : cocycles φ) (hf : Exact3 f) : HasShape (Ext f) target := by
  obtain ⟨e⟩ := quotient_ext f hf
  have hs := hq.iso e.symm
  let : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let : Finite (Ext f) := Finite.of_injective (fun u : Ext f => (u.a,u.x))
    (fun _ _ h => Ext.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h3 : Nat.card (series (Ext f) 3) = 8 := by
    rw [hf]
    let t : A → (proj f).ker := fun a => ⟨inc f a,rfl⟩
    refine (Nat.card_congr (Equiv.ofBijective t ⟨?_,?_⟩)).symm.trans ha
    · exact fun _ _ h => inc_injective (congrArg Subtype.val h)
    · rintro ⟨u,hu⟩
      exact ⟨u.a,Subtype.ext ((Ext.mem_ker.mp hu).symm)⟩
  obtain ⟨_,h4,h5⟩ := ShortNextRank.layers base T f ((ShortNextRank.exact_iff base T f).mp hf)
  intro j
  by_cases hj : j ≤ 3
  · have h := series_quotient_card_mul (G := Ext f) (i := j) (N := series (Ext f) 3)
      (series_antitone hj)
    rw [hs j,h3] at h
    rw [← h]
    interval_cases j <;> rfl
  by_cases hj' : j = 4
  · subst j
    rw [h4]
    let t : ZMod 2 → fourth f μ ν := fun b => ⟨inc f (z b),rfl,(hk _).mpr ⟨b,rfl⟩⟩
    have bij : Function.Bijective t := by
      constructor
      · exact fun _ _ h => hz (inc_injective (congrArg Subtype.val h))
      · rintro ⟨u,hu,hμ,hν⟩
        obtain ⟨b,hb⟩ := (hk _).mp ⟨hμ,hν⟩
        exact ⟨b,Subtype.ext (Ext.ext hb hu.symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective t bij),Nat.card_eq_fintype_card,ZMod.card]
    rfl
  rw [series_stays (show 5 ≤ j by omega) h5.ends,Subgroup.card_bot,
    List.drop_eq_nil_of_le (show target.length ≤ j by change 5 ≤ j; omega)]
  rfl

theorem ext_in_fiber (hQ : HasCode Q r) (f : cocycles φ) (hf : Exact3 f)
    (hs : HasShape (Ext f) target) :
    ∃ a : Law 2048, profile (isoType a) = target ∧ PC.ShortMark.Over 3 r (isoType a) ∧
      Nonempty (Ext f ≃* Carrier a) := by
  have hc : Nat.card (Ext f) = 2048 := shape_card hs
  let : Finite (Ext f) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a,⟨e⟩⟩ := represented (Ext f) hc
  obtain ⟨d⟩ := quotient_ext f hf
  have h := hQ.iso (d.symm.trans (QuotientGroup.congr _ _ e.symm (series_iso e.symm _)))
  exact ⟨a,(shape_iff_profile _ _ (by decide +kernel)).mp (hs.iso e.symm),⟨a,rfl,h⟩,⟨e.symm⟩⟩

#print axioms shape_ext
#print axioms ext_in_fiber
end Gruppen2048.Fifth.ShortMark
