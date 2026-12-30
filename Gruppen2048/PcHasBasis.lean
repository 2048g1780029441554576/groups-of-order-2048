module

public import Gruppen2048.PcLayerSlide

/-!
# Gruppen mit vorgegebener Maskenbasis

Ein Paar aus Elterncode und Maskenbasis beschreibt eine Gruppe G, wenn G
auf eine Gruppe mit diesem Code projiziert, der Kern die Ordnung 2^k hat
und alle nichtleeren Teilsummen der Basis als eindimensionale Faktoren
auftreten. Die Eigenschaft ist invariant unter Isomorphie. Die Projektion
lässt sich auf jede markierte Elterngruppe mit demselben Code übertragen,
und der Elterncode wird vom Quotienten nach der letzten Schicht realisiert.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- G ist eine Erweiterung einer Gruppe mit Code e.1 und Profil p, deren
Kern die Ordnung 2^k hat und die alle Masken aus dem Erzeugnis von e.2
als eindimensionale Faktoren besitzt. -/
def HasBasis (p : List ℕ) (k : ℕ) (G : Type) [Group G] (e : Code × List ℕ) : Prop :=
  ∃ (H : Type) (_ : Group H), HasShape H p ∧
    ∃ (φ : G →* H) (xs : List H), Function.Surjective φ ∧ Nat.card φ.ker = 2^k ∧
      Presents e.1 xs ∧ ∀ a ∈ (combos e.2).tail, HasLine φ e.1 xs a

/-- Ein Isomorphismus auf eine möglicherweise andere Elterngruppe wirkt
gleichzeitig auf die Projektion und auf die Erzeugerliste. -/
theorem HasLine.map_codomain {G H L : Type} [Group G] [Group H] [Group L]
    {rs : Code} {xs : List H} {a : ℕ} {φ : G →* H}
    (h : HasLine φ rs xs a) (σ : H ≃* L) :
    HasLine (σ.toMonoidHom.comp φ) rs (xs.map σ) a := by
  obtain ⟨A,_,q,ψ,ws,z,hq,hp,hm,hz⟩ := h
  refine ⟨A,_,q,σ.toMonoidHom.comp ψ,ws,z,fun x => congrArg σ (hq x),hp,?_,?_⟩
  · rw [← hm,List.map_map]
    rfl
  · rw [MonoidHom.comp_apply,hz,map_one]

/-- Die Beschreibung durch eine Maskenbasis ist invariant unter Isomorphie. -/
theorem HasBasis.iso {p : List ℕ} {k : ℕ} {G K : Type} [Group G] [Group K]
    {e : Code × List ℕ} (h : HasBasis p k G e) (f : G ≃* K) : HasBasis p k K e := by
  obtain ⟨H,_,hh,φ,xs,hφ,hk,hp,hl⟩ := h
  refine ⟨H,_,hh,φ.comp f.symm.toMonoidHom,xs,hφ.comp f.symm.surjective,?_,hp,?_⟩
  · have ek : (φ.comp f.symm.toMonoidHom).ker ≃ φ.ker :=
      f.symm.toEquiv.subtypeEquiv (fun _ => Iff.rfl)
    exact (Nat.card_congr ek).trans hk
  · intro a ha
    exact (hl a ha).precomp f.symm.toMonoidHom (fun _ => rfl)

theorem HasBasis.iso_iff {p : List ℕ} {k : ℕ} {G K : Type} [Group G] [Group K]
    {e : Code × List ℕ} (f : G ≃* K) : HasBasis p k G e ↔ HasBasis p k K e :=
  ⟨fun h => h.iso f,fun h => h.iso f.symm⟩

/-- Die Basis darf durch jede Liste ersetzt werden, deren nichtleere
Teilsummen schon unter den bisherigen vorkommen. -/
theorem HasBasis.mono {p : List ℕ} {k : ℕ} {G : Type} [Group G]
    {rs : Code} {bs cs : List ℕ} (h : HasBasis p k G (rs,bs))
    (hs : ∀ a ∈ (combos cs).tail, a ∈ (combos bs).tail) : HasBasis p k G (rs,cs) := by
  obtain ⟨H,_,hh,φ,xs,hφ,hk,hp,hl⟩ := h
  exact ⟨H,_,hh,φ,xs,hφ,hk,hp,fun a ha => hl a (hs a ha)⟩

/-- Die Projektion lässt sich auf jede vorgegebene Realisierung des
Elterncodes übertragen, samt allen Faktoren zu den Teilsummen der Basis. -/
theorem HasBasis.project {p : List ℕ} {k : ℕ} {G H : Type} [Group G] [Group H]
    {rs : Code} {bs : List ℕ} {xs : List H}
    (h : HasBasis p k G (rs,bs)) (hp : Presents rs xs) :
    ∃ φ : G →* H, Function.Surjective φ ∧ Nat.card φ.ker = 2^k ∧
      ∀ a ∈ (combos bs).tail, HasLine φ rs xs a := by
  obtain ⟨L,_,_,φ,ys,hφ,hk,hy,hl⟩ := h
  have hy' : Presents rs ys := hy
  obtain ⟨f,hf⟩ := hy'.exists_mulEquiv hp
  refine ⟨f.toMonoidHom.comp φ,f.surjective.comp hφ,?_,?_⟩
  · -- Das Nachschalten eines Isomorphismus ändert den Kern nicht.
    have he : (f.toMonoidHom.comp φ).ker = φ.ker := by
      ext x
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
      exact map_eq_one_iff f f.injective
    rw [he]
    exact hk
  · intro a ha
    have hla : HasLine φ rs ys a := hl a ha
    rw [← hf]
    exact hla.map_codomain f

/-- Der Quotient nach der letzten Schicht realisiert den Elterncode, weil
der Projektionskern mit dem letzten Reihenglied übereinstimmt. -/
theorem HasBasis.parent {p : List ℕ} {k : ℕ} {G : Type} [Group G] [Finite G]
    {rs : Code} {bs : List ℕ} (h : HasBasis p k G (rs,bs))
    (hg : HasShape G (p ++ [k])) : HasCode (G ⧸ series G p.length) rs := by
  obtain ⟨H,_,hh,φ,xs,hφ,hk,hp,_⟩ := h
  have hp' : Presents rs xs := hp
  have hker : φ.ker = series G p.length := hg.layer_ker_eq hh φ hφ hk
  have e : (G ⧸ series G p.length) ≃* H :=
    (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ)
  exact HasCode.iso ⟨xs,hp'⟩ e.symm

end Gruppen2048.PC
