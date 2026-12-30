module

public import Gruppen2048.Burnside

/-!
# Gewichtete Fixpunktsumme über Konjugationsklassen

Zur Zertifizierung einer Repräsentantenliste genügen paarweise
nichtkonjugierte Elemente, untere Schranken für ihre Klassengrößen und
die richtige Gesamtsumme. Weil die Klassen disjunkt sind, erzwingt die
Gesamtsumme sowohl Vollständigkeit als auch die exakten Gewichte.
-/

@[expose] public section

namespace Gruppen2048.Binary

variable {d k : ℕ}

/-- Die Zentralisatorbedingung ist eine schwache Schranke. Weder die
Vollständigkeit der Liste noch genaue Klassengrößen werden vorausgesetzt. -/
structure ClassList (xs : List (BasisChange d × ℕ)) : Prop where
  pairwise : xs.Pairwise (fun x y => ¬ IsConj x.1 y.1)
  bound : ∀ x ∈ xs, x.2 * Nat.card (Subgroup.centralizer ({x.1} : Set (BasisChange d))) ≤ frames d d
  total : (xs.map Prod.snd).sum = frames d d

section Counting

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem class_card_mul (u : G) :
    (conjugatesOf u).ncard * Nat.card (Subgroup.centralizer {u}) = Nat.card G := by
  rw [← Subgroup.index_centralizer_eq_ncard, Subgroup.index_mul_card]

/-- In jeder Restmenge ist die Summe der noch ausstehenden Gewichte durch
die Größe der Menge beschränkt. Bei Gleichheit liefert jede Klasse ihren
exakten Beitrag und die Klassen überdecken die Restmenge. -/
private theorem class_sum_aux (f : G → ℕ) (hf : ∀ x y, IsConj x y → f x = f y)
    (xs : List (G × ℕ)) (s : Finset G)
    (hp : xs.Pairwise (fun x y => ¬ IsConj x.1 y.1))
    (hw : ∀ x ∈ xs, x.2 ≤ (conjugatesOf x.1).ncard)
    (hs : ∀ x ∈ xs, ∀ y, IsConj x.1 y → y ∈ s) :
    (xs.map Prod.snd).sum ≤ s.card ∧
    ((xs.map Prod.snd).sum = s.card →
      (∑ g ∈ s, f g) = (xs.map (fun x => x.2 * f x.1)).sum ∧
      (∀ x ∈ xs, x.2 = (conjugatesOf x.1).ncard) ∧
      (∀ g ∈ s, ∃ x ∈ xs, IsConj x.1 g)) := by
  classical
  induction xs generalizing s with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.zero_le, true_and]
    intro h
    have hz := Finset.card_eq_zero.mp h.symm
    simp [hz]
  | cons x xs ih =>
    let c := (Set.toFinite (conjugatesOf x.1)).toFinset
    have hm (g : G) : g ∈ c ↔ IsConj x.1 g := Set.Finite.mem_toFinset _
    have hc : (conjugatesOf x.1).ncard = c.card := Set.ncard_eq_toFinset_card _
    have hsub : c ⊆ s := fun g hg => hs x List.mem_cons_self g ((hm g).mp hg)
    have hsize := Finset.card_sdiff_add_card_eq_card hsub
    have hx : x.2 ≤ c.card := (hw x List.mem_cons_self).trans_eq hc
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hp
    have hrest (u) (hu : u ∈ xs) (g) (hg : IsConj u.1 g) : g ∈ s \ c := by
      refine Finset.mem_sdiff.mpr ⟨hs u (List.mem_cons_of_mem _ hu) g hg, ?_⟩
      intro hgc
      exact ha u hu (((hm g).mp hgc).trans hg.symm)
    obtain ⟨hle, heq⟩ := ih (s \ c) hb (fun u hu => hw u (List.mem_cons_of_mem _ hu)) hrest
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro ht
    have hx' : x.2 = c.card := by omega
    obtain ⟨hsum,hw',hs'⟩ := heq (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have hsumc : (∑ g ∈ c, f g) = c.card * f x.1 := by
        rw [Finset.sum_eq_card_nsmul (b := f x.1) (fun g hg => (hf _ _ ((hm g).mp hg)).symm),
          smul_eq_mul]
      rw [← Finset.sum_sdiff hsub, hsum, hsumc, hx', add_comm]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hx'.trans hc.symm
      · exact hw' u hu
    · intro g hg
      by_cases hgc : g ∈ c
      · exact ⟨x, List.mem_cons_self, (hm g).mp hgc⟩
      obtain ⟨u,hu,hug⟩ := hs' g (Finset.mem_sdiff.mpr ⟨hg,hgc⟩)
      exact ⟨u, List.mem_cons_of_mem _ hu, hug⟩

end Counting

variable {xs : List (BasisChange d × ℕ)}

private theorem ClassList.sum_and_complete [Fintype (BasisChange d)] (hx : ClassList xs)
    (f : BasisChange d → ℕ) (hf : ∀ x y, IsConj x y → f x = f y) :
    (∑ g, f g) = (xs.map (fun x => x.2 * f x.1)).sum ∧
    (∀ x ∈ xs, x.2 = (conjugatesOf x.1).ncard) ∧
    (∀ g, ∃ x ∈ xs, IsConj x.1 g) := by
  have hw (x) (h : x ∈ xs) : x.2 ≤ (conjugatesOf x.1).ncard := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := Subgroup.centralizer {x.1}))
    rw [class_card_mul, basis_count]
    exact hx.bound x h
  have ht : (xs.map Prod.snd).sum = (Finset.univ : Finset (BasisChange d)).card := by
    rw [hx.total, ← basis_count, Nat.card_eq_fintype_card, Finset.card_univ]
  obtain ⟨hs,hsize,hfull⟩ :=
    (class_sum_aux f hf xs Finset.univ hx.pairwise hw (fun _ _ g _ => Finset.mem_univ g)).2 ht
  exact ⟨hs,hsize,fun g => hfull g (Finset.mem_univ g)⟩

/-- Alle vorgeschlagenen Gewichte sind die exakten Klassengrößen. -/
theorem ClassList.weight (hx : ClassList xs) (x) (h : x ∈ xs) :
    x.2 = (conjugatesOf x.1).ncard := by
  let := bases d
  exact (hx.sum_and_complete (fun _ => 0) (fun _ _ _ => rfl)).2.1 x h

/-- Jedes Gruppenelement ist zu einem Vertreter aus der Liste konjugiert. -/
theorem ClassList.complete (hx : ClassList xs) (g : BasisChange d) :
    ∃ x ∈ xs, IsConj x.1 g := by
  let := bases d
  exact (hx.sum_and_complete (fun _ => 0) (fun _ _ _ => rfl)).2.2 g

/-- Eine Klassenfunktion lässt sich als gewichtete Summe über die Liste berechnen. -/
theorem ClassList.sum_eq [Fintype (BasisChange d)] (hx : ClassList xs)
    (f : BasisChange d → ℕ) (hf : ∀ x y, IsConj x y → f x = f y) :
    (∑ g, f g) = (xs.map (fun x => x.2 * f x.1)).sum :=
  (hx.sum_and_complete f hf).1

private theorem fixedBy_conj {G V : Type} [Group G] [MulAction G V]
    {a b : G} (h : IsConj a b) :
    Nat.card (MulAction.fixedBy V a) = Nat.card (MulAction.fixedBy V b) := by
  obtain ⟨s,rfl⟩ := isConj_iff.mp h
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (MulAction.toPerm s) ?_
  intro v
  change a • v = v ↔ (s * a * s⁻¹) • (s • v) = s • v
  rw [mul_smul, inv_smul_smul, mul_smul]
  exact (MulAction.toPerm s).injective.eq_iff.symm

/-- Die Zahl der Fixpunkte ist in beiden Argumenten konjugationsinvariant. -/
theorem fixed_isConj {b b' : BasisChange d} {a a' : BasisChange k}
    (hb : IsConj b b') (ha : IsConj a a') : fixed b a = fixed b' a' := by
  rw [fixed_eq (b,a), fixed_eq (b',a')]
  apply fixedBy_conj
  obtain ⟨u,hu⟩ := isConj_iff.mp hb
  obtain ⟨v,hv⟩ := isConj_iff.mp ha
  exact isConj_iff.mpr ⟨(u,v), Prod.ext hu hv⟩

/-- Reduktion der gesamten Fixpunktsumme auf zwei gewichtete Repräsentantenlisten. -/
theorem mass_reps (xs : List (BasisChange d × ℕ)) (ys : List (BasisChange k × ℕ))
    (hx : ClassList xs) (hy : ClassList ys) :
    mass d k = (xs.map (fun x => (ys.map (fun y => x.2 * y.2 * fixed x.1 y.1)).sum)).sum := by
  let := bases d
  let := bases k
  have hleft (b b' : BasisChange d) (hb : IsConj b b') :
      (∑ a : BasisChange k, fixed b a) = ∑ a : BasisChange k, fixed b' a :=
    Finset.sum_congr rfl (fun a _ => fixed_isConj hb (IsConj.refl a))
  change (∑ b : BasisChange d, ∑ a : BasisChange k, fixed b a) = _
  rw [hx.sum_eq _ hleft]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [hy.sum_eq (fixed x.1) (fun _ _ => fixed_isConj (IsConj.refl x.1))]
  simp only [mul_assoc, List.sum_map_mul_left]

end Gruppen2048.Binary
