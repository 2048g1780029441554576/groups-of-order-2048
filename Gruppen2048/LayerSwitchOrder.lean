module

public import Gruppen2048.LayerSwitchPartition

/-! Eine vollständige Elternliste liefert durch Filtern eine echte
Aufzählung des Markenstabilisators ohne Mehrfachzählung. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Switch.Entry
open Third Third.Pairing Third.Wide Third.Support Third.Wide.Three Orb Root Big

variable {d e h : ℕ} {s : Family d e} {ps : List PQ}

def fixes (r : Entry s h) (ps : List PQ) :=
  ps.filter (Word.test d e r.word r.word)

theorem parent_full {s : Family (d+0) e} (ha : Scope d 0 s ps) :
    ∀ P ∈ Third.Wide.parent s, ∃ z ∈ ps, pick (d+0) z.1 = P := by
  intro P hp
  obtain ⟨z,hz,he⟩ := ha.covers P hp
  exact ⟨z,hz,LinearEquiv.ext fun v => (coords d 0).injective
    (Prod.ext (he v).symm (Subsingleton.elim _ _))⟩

theorem member (r : Entry s h) (ha : Root.Action s ps) (z : PQ) (hz : z ∈ ps) :
    z ∈ r.fixes ps ↔ r.label.carries r.label (pick d z.1) := by
  have hc := ha.valid z hz
  rw [fixes,List.mem_filter,and_iff_right hz,Word.test_iff r.ok r.ok _ _ hc.p hc.q hc.quad_eq]
  refine ⟨fun h => ⟨_,hc.quad_eq,h⟩,?_⟩
  rintro ⟨Q,hq,he⟩
  have : Q = pick e z.2 := middle_match_unique s s _ _ _ hq hc.quad_eq
  subst Q
  exact he

noncomputable def enumerate (r : Entry s h) (ha : Root.Action s ps)
    (hu : (ps.map Prod.fst).Nodup)
    (hall : ∀ P ∈ Third.Wide.parent s, ∃ z ∈ ps, pick d z.1 = P) :
    Fin (r.fixes ps).length ≃ Mark.H r.label := by
  let L := r.fixes ps
  have hs : L.Sublist ps := List.filter_sublist
  have hm (i : Fin L.length) : L.get i ∈ ps := hs.subset (L.get_mem i)
  let f (i : Fin L.length) : Mark.H r.label :=
    ⟨pick d (L.get i).1,(member r ha _ (hm i)).mp (L.get_mem i)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    have hh : pick d (L.get i).1 = pick d (L.get j).1 := congrArg Subtype.val he
    have hp := (ha.valid _ (hm i)).p
    rw [hh] at hp
    have hx := enc_unique hp (ha.valid _ (hm j)).p
    have hn := hu.sublist (hs.map Prod.fst)
    have he' := List.nodup_iff_injective_get.mp hn
      (a₁ := (⟨i.val,by simpa using i.isLt⟩ : Fin (L.map Prod.fst).length))
      (a₂ := (⟨j.val,by simpa using j.isLt⟩ : Fin (L.map Prod.fst).length))
      (by simpa using hx)
    exact Fin.ext (congrArg (@Fin.val (L.map Prod.fst).length) he')
  · rintro ⟨P,hP⟩
    have hh : P ∈ Third.Wide.parent s := by
      obtain ⟨Q,hq,_⟩ := hP
      exact (middle_match_iff _ _ _).mpr ⟨Q,hq⟩
    obtain ⟨z,hz,rfl⟩ := hall P hh
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((member r ha z hz).mpr hP)
    exact ⟨i,Subtype.ext (congrArg (fun z : PQ => pick d z.1) hi)⟩

theorem order {s : Family (d+0) e} (r : Entry s h) (ha : Scope d 0 s ps)
    (hu : (ps.map Prod.fst).Nodup) :
    Nat.card (Mark.H r.label) = (r.fixes ps).length :=
  (Nat.card_congr (enumerate r ha.moves hu (parent_full ha)).symm).trans (Nat.card_fin _)

#print axioms enumerate
#print axioms order
end Gruppen2048.Binary.Fourth.Layer.Switch.Entry
