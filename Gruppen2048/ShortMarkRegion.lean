module
public import Gruppen2048.ShortMarkShape

/-! Eine Wirkung bestimmt einen Teil der Faser, dessen Mächtigkeit durch
die volle Paarwirkung auf den zulässigen Klassen berechnet wird. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC PC.ShortMark Ext State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q A B : Type} [Group Q] [AddCommGroup A] [AddCommGroup B]
  {φ : Q →* AddAut A} {ψ : Q →* AddAut B} {r : Code} {n : ℕ}

def region (φ : Q →* AddAut A) : Set (OfShape target) :=
  {u | ∃ (a : Law 2048) (f : cocycles φ), isoType a = u.val ∧ Exact3 f ∧ Nonempty (Ext f ≃* Carrier a)}

theorem inside (hQ : HasCode Q r) {u : OfShape target} (hu : u ∈ region φ) :
    Over 3 r u.val := by
  obtain ⟨a,f,ha,hf,⟨e⟩⟩ := hu
  obtain ⟨d⟩ := quotient_ext f hf
  exact ⟨a,ha,hQ.iso (d.symm.trans (QuotientGroup.congr _ _ e (series_iso e _)))⟩

theorem Related.regions (h : Related φ ψ) : region φ = region ψ := by
  have sub : ∀ {U V : Type} [AddCommGroup U] [AddCommGroup V] {ρ : Q →* AddAut U}
      {σ : Q →* AddAut V}, Related ρ σ → region ρ ⊆ region σ := by
    rintro U V _ _ ρ σ hp u ⟨a,f,ha,hf,⟨e⟩⟩
    obtain ⟨f',hf',⟨d⟩⟩ := hp.transfer f hf
    exact ⟨a,f',ha,hf',⟨d.symm.trans e⟩⟩
  exact Set.Subset.antisymm (sub h) (sub h.symm)

theorem intersect {u : OfShape target} (h : u ∈ region φ) (k : u ∈ region ψ) :
    Related φ ψ := by
  obtain ⟨a,f,ha,hf,⟨e⟩⟩ := h
  obtain ⟨b,g,hb,hg,⟨d⟩⟩ := k
  obtain ⟨a'⟩ := (isoType_eq_iff _ _).mp (ha.trans hb.symm)
  exact necessary hf hg (e.trans (a'.trans d.symm))

theorem numbered (hQ : HasCode Q r)
    (hs : ∀ f : cocycles φ, Exact3 f → HasShape (Ext f) target)
    (h : Cnt (⊤ : Subgroup (pairs φ)) {x : Classes φ | FullClass x} n) :
    (region φ).ncard = n := by
  obtain ⟨l,rfl,hmem,hd,hcover⟩ := h
  have realize (i : Fin l.length) : ∃ t : region φ, ∃ (a : Law 2048) (f : cocycles φ),
      isoType a = t.val.val ∧ (QuotientAddGroup.mk f : Classes φ) = l.get i ∧ Exact3 f ∧
        Nonempty (Ext f ≃* Carrier a) := by
    obtain ⟨f,he,hf⟩ := hmem (l.get i) (List.get_mem _ _)
    obtain ⟨a,ha,_,e⟩ := ext_in_fiber hQ f hf (hs f hf)
    exact ⟨⟨⟨isoType a,ha⟩,a,f,rfl,hf,e⟩,a,f,rfl,he,hf,e⟩
  choose t a f ha he hf hi using realize
  have inj : Function.Injective t := by
    intro i j ht
    have hu : isoType (a i) = isoType (a j) :=
      (ha i).trans ((congrArg (fun w => w.val.val) ht).trans (ha j).symm)
    have lt (i j : Fin l.length) (hij : i.val < j.val)
        (heq : isoType (a i) = isoType (a j)) : False := by
      obtain ⟨e⟩ := (isoType_eq_iff _ _).mp heq
      obtain ⟨d⟩ := hi i
      obtain ⟨d'⟩ := hi j
      obtain ⟨g,hg⟩ := (same_class (hf i) (hf j)).mp ⟨d.trans (e.trans d'.symm)⟩
      rw [he i,he j] at hg
      exact List.pairwise_iff_getElem.mp hd _ _ i.isLt j.isLt hij g (Subgroup.mem_top _) hg
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (lt i j h hu).elim
    · exact Fin.ext h
    · exact (lt j i h hu.symm).elim
  have sur : Function.Surjective t := by
    rintro ⟨u,b,g,hb,hg,⟨e⟩⟩
    obtain ⟨x,hx,s,_,hs'⟩ := hcover _ ((full_mk g).mpr hg)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    rw [← he i] at hs'
    obtain ⟨d⟩ := (same_class (hf i) hg).mpr ⟨s,hs'⟩
    obtain ⟨d'⟩ := hi i
    have hu := (isoType_eq_iff (a i) b).mpr ⟨d'.symm.trans (d.trans e)⟩
    exact ⟨i,Subtype.ext (Subtype.ext ((ha i).symm.trans (hu.trans hb)))⟩
  exact (Nat.card_congr (Equiv.ofBijective t ⟨inj,sur⟩).symm).trans (Nat.card_fin _)

#print axioms Related.regions
#print axioms intersect
#print axioms numbered
end Gruppen2048.Fifth.ShortMark
