module
public import Gruppen2048.ShortMarkFiber
public import Mathlib.Data.Set.Card

/-! Die Eltern über ausgelassenen Codes sind leer. Es genügt, die
übrigen Quotienten zu zählen, in der Reihenfolge der ursprünglichen Stufe. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.PC.ShortMark
open TwoTwoThree

def Retain (p : List ℕ) (k : ℕ) (rs ss : List Code) : Prop :=
  ss.Sublist rs ∧ ∀ r ∈ rs, r ∈ ss ∨ Piece p k r []

variable {p q : List ℕ} {i k l : ℕ} {r : Code} {rs ss us vs : List Code} {t : Code → ℕ → Bool}

theorem Retain.keep : Retain p k [r] [r] := ⟨List.Sublist.refl _,fun _ h => .inl h⟩
theorem Retain.omit (h : Piece p k r []) : Retain p k [r] [] := by
  refine ⟨List.nil_sublist _,?_⟩
  intro s hs
  obtain rfl := List.mem_singleton.mp hs
  exact .inr h

theorem Retain.join (h : Retain p k rs ss) (h' : Retain p k us vs) :
    Retain p k (rs ++ us) (ss ++ vs) := by
  refine ⟨h.1.append h'.1,?_⟩
  intro s hs
  rcases List.mem_append.mp hs with hm | hm
  · exact (h.2 _ hm).imp_left (fun hn => List.mem_append.mpr (.inl hn))
  · exact (h'.2 _ hm).imp_left (fun hn => List.mem_append.mpr (.inr hn))

def Covers (q : List ℕ) (i : ℕ) (rs : List Code) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], HasShape G q →
    ∃ r ∈ rs, HasCode (G ⧸ series G i) r

theorem Retain.parents (h : Retain p k rs ss) (s : Stage p t rs) :
    Covers (p ++ [k]) p.length ss := by
  intro G _ _ hg
  obtain ⟨u,hu,hc⟩ := s.cover _ hg.layer_parent
  rcases h.2 u hu with hm | he
  · exact ⟨u,hm,hc⟩
  · obtain ⟨_,hn,_⟩ := he.cover hg hc
    contradiction

theorem Covers.next (h : Covers q i rs) (hi : i ≤ q.length) :
    Covers (q ++ [l]) i rs := by
  intro G _ _ hg
  obtain ⟨u,hu,hc⟩ := h _ hg.layer_parent
  exact ⟨u,hu,(quotient_twice hi).mp hc⟩

noncomputable def number (q : List ℕ) (i : ℕ) (r : Code) := Nat.card (Fiber q i r)

def overList (q : List ℕ) (i : ℕ) (rs : List Code) : Set (OfShape q) :=
  {u | ∃ r ∈ rs, Over i r u.val}

theorem overList_sum (q : List ℕ) (i : ℕ) (ha : rs.Pairwise Apart) :
    (overList q i rs).ncard = (rs.map (number q i)).sum := by
  induction ha with
  | nil =>
    have h : overList q i [] = ∅ := by ext; simp [overList]
    simp [h]
  | @cons r rs h _ ih =>
    let U : Set (OfShape q) := {u | Over i r u.val}
    have he : overList q i (r :: rs) = U ∪ overList q i rs := by
      ext u
      simp [overList,U]
    have hd : Disjoint U (overList q i rs) := by
      apply Set.disjoint_left.mpr
      rintro u ⟨a,ha,hc⟩ ⟨s,hs,hh⟩
      rw [← ha] at hh
      exact h s hs hc ((over_iff a).mp hh)
    rw [he,Set.ncard_union_eq hd,ih,List.map_cons,List.sum_cons]
    rfl

theorem Covers.sum (h : Covers q i rs) (ha : rs.Pairwise Apart) :
    profileCount q = (rs.map (number q i)).sum := by
  have he : overList q i rs = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨u,hu⟩
    obtain ⟨a,rfl⟩ : ∃ a : Law 2048, isoType a = u := Quotient.exists_rep u
    have hg : HasShape (Carrier a) q := by rw [← hu]; exact actual_shape a
    obtain ⟨r,hr,hc⟩ := h _ hg
    exact ⟨r,hr,a,rfl,hc⟩
  rw [← overList_sum q i ha,he,Set.ncard_univ]
  rfl

#print axioms Retain.parents
#print axioms Covers.next
#print axioms Covers.sum
end Gruppen2048.PC.ShortMark
