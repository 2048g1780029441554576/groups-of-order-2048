module

public import Gruppen2048.PcHasBasis
public import Gruppen2048.PcLinePlane

/-!
# Eine gute Basis bestimmt alle zulässigen Faktoren

Eine Liste der Länge `k`, deren nichtleere Teilsummen alle zulässig sind,
ist linear unabhängig, denn die Null ist nie zulässig. Ihre Teilsummen
erreichen daher die Schranke `2^k - 1` für die eindimensionalen Faktoren.
Eine Gruppe mit dieser Basis besitzt also genau diese zulässigen Faktoren.
Daraus folgt, dass eine gute Basis genau einen Isomorphietyp beschreibt.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Eine gute Basis hat die Länge `k`, und jede nichtleere Teilsumme
liegt in der Liste `vs` der zulässigen Masken. -/
def GoodBasis (k : ℕ) (vs bs : List ℕ) : Prop :=
  bs.length = k ∧ ∀ a ∈ (combos bs).tail, a ∈ vs

/-- Jeder Eintrag einer Liste ist eine ihrer nichtleeren Teilsummen. -/
theorem basis_mem_tail_combos {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ∈ (combos l).tail := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  rw [← maskLines_get]
  exact maskLines_basis_mem l.get i

/-- Die Anzahl der nichtleeren Teilsummen einer guten Basis. -/
theorem GoodBasis.tail_length {k : ℕ} {vs bs : List ℕ} (hb : GoodBasis k vs bs) :
    (combos bs).tail.length + 1 = 2^k := by
  have h := combos_length bs
  rw [combos_eq_zero_cons_tail, List.length_cons, hb.1] at h
  exact h

/-- Jede nichtleere Teilsumme einer guten Basis ist normiert und
besteht den Test. -/
theorem GoodBasis.admissible {k : ℕ} {rs : Code} {t : Code → ℕ → Bool} {bs : List ℕ}
    (hb : GoodBasis k (viable rs t) bs) {a : ℕ} (ha : a ∈ (combos bs).tail) :
    a ∈ normalBits rs ∧ t rs a = true :=
  plane_mem_viable.mp (hb.2 a ha)

/-- Die Null ist keine nichtleere Teilsumme einer guten Basis. -/
theorem GoodBasis.zero_not_mem {H : Type} [Group H] {p : List ℕ}
    {t : Code → ℕ → Bool} {rs : Code} {xs : List H} {k : ℕ} {bs : List ℕ}
    (hb : GoodBasis k (viable rs t) bs) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) : 0 ∉ (combos bs).tail := fun h =>
  Bool.false_ne_true ((test_zero hp hh hr hpos).symm.trans (hb.admissible h).2)

/-- Die nichtleeren Teilsummen einer guten Basis sind paarweise verschieden. -/
theorem GoodBasis.tail_nodup {H : Type} [Group H] {p : List ℕ}
    {t : Code → ℕ → Bool} {rs : Code} {xs : List H} {k : ℕ} {bs : List ℕ}
    (hb : GoodBasis k (viable rs t) bs) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) : (combos bs).tail.Nodup :=
  ((combos_nodup_iff bs).mpr (hb.zero_not_mem hp hh hpos hr)).tail

/-- Besitzt eine Gruppe eine gute Basis, so sind ihre zulässigen Faktoren
über der markierten Elterngruppe genau die nichtleeren Teilsummen. -/
theorem HasBasis.factors {G H : Type} [Group G] [Finite G] [Group H] {p : List ℕ}
    {t : Code → ℕ → Bool} {rs : Code} {xs : List H} {k : ℕ} {bs : List ℕ}
    (h : HasBasis p k G (rs,bs)) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs) (hg : HasShape G (p ++ [k]))
    (hb : GoodBasis k (viable rs t) bs) :
    ∃ φ : G →* H, Function.Surjective φ ∧ Nat.card φ.ker = 2^k ∧
      ∀ a ∈ normalBits rs, t rs a = true →
        (HasLine φ rs xs a ↔ a ∈ (combos bs).tail) := by
  obtain ⟨φ,hs,hk,hl⟩ := h.project hp
  -- Die Teilsummen sind zulässige Faktoren und erreichen die Schranke.
  have hv : ∀ a ∈ (combos bs).tail,
      a ∈ normalBits rs ∧ t rs a = true ∧ HasLine φ rs xs a := fun a ha =>
    ⟨(hb.admissible ha).1,(hb.admissible ha).2,hl a ha⟩
  have hall := layer_line_exhaust hg hh hpos hs hk hp hr
    (hb.tail_nodup hp hh hpos hr) hv hb.tail_length
  exact ⟨φ,hs,hk,fun a ha hat => ⟨fun hal => hall a ha hat hal,fun hm => hl a hm⟩⟩

/-- Jede gute Basis wird durch eine Gruppe der passenden Gestalt realisiert. -/
theorem GoodBasis.sound {H : Type} [Group H] {p : List ℕ} {t : Code → ℕ → Bool}
    {rs : Code} {xs : List H} {k : ℕ} {bs : List ℕ}
    (hb : GoodBasis k (viable rs t) bs) (hp : Presents rs xs) (hh : HasShape H p)
    (hr : Ready p t rs) :
    ∃ (G : Type) (_ : Group G), HasShape G (p ++ [k]) ∧ HasBasis p k G (rs,bs) := by
  have hn : ∀ x ∈ bs, x ∈ normalBits rs := fun x hx =>
    (hb.admissible (basis_mem_tail_combos hx)).1
  have ht : ∀ x ∈ (combos bs).tail, t rs x = true := fun x hx =>
    (hb.admissible hx).2
  obtain ⟨G,hG,_,φ,hg,hs,hk,hl⟩ := plane_realize_list hb.1 hp hh hr hn ht
  exact ⟨G,hG,hg,H,inferInstance,hh,φ,xs,hs,hk,hp,hl⟩

/-- Zwei Gruppen derselben Gestalt mit derselben guten Basis sind isomorph. -/
theorem GoodBasis.unique {H : Type} [Group H] {p : List ℕ} {t : Code → ℕ → Bool}
    {rs : Code} {xs : List H} {k : ℕ} {bs : List ℕ}
    (hb : GoodBasis k (viable rs t) bs) (hp : Presents rs xs) (hh : HasShape H p)
    (hpos : 0 < p.length) (hr : Ready p t rs)
    {G K : Type} [Group G] [Finite G] [Group K] [Finite K]
    (hg : HasShape G (p ++ [k])) (hK : HasShape K (p ++ [k]))
    (hG : HasBasis p k G (rs,bs)) (hL : HasBasis p k K (rs,bs)) :
    Nonempty (G ≃* K) := by
  obtain ⟨φ,hφ,hkφ,hlφ⟩ := hG.factors hp hh hpos hr hg hb
  obtain ⟨χ,hχ,hkχ,hlχ⟩ := hL.factors hp hh hpos hr hK hb
  -- Beide Projektionen haben bezüglich derselben Markierung dieselben Faktoren.
  exact (hK.layer_unmarked_iff hg hh hpos χ hχ hkχ φ hφ hkφ hp hr).mpr
    ⟨xs,hp,fun a ha hat => (hlχ a ha hat).trans (hlφ a ha hat).symm⟩

end Gruppen2048.PC
