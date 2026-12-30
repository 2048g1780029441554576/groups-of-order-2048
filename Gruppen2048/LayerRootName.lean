module

public import Gruppen2048.LayerRootBatch

/-! A label for the whole orbit, independent of the chosen representative. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k n : ℕ} {s : Family d e} {M : List PQ} {l : Rays}
  {A B : Datum d e h} {w : Wire}

def stamps (s : Family d e) (l : Rays) (A : Datum d e h) : Set ℕ :=
  {z | ∃ (B : Datum d e h) (g : Changes3 d e h), B.s = s ∧ B.Admits A g ∧
    mark (low B) 1 1 l = z}

noncomputable def label (s : Family d e) (l : Rays) (f : ℕ → ℕ) (A : Datum d e h) :=
  f (sSup (insert 0 (stamps s l A)))

theorem label_eq {g : Changes3 d e h} (hg : A.Admits B g)
    (s : Family d e) (l : Rays) (f : ℕ → ℕ) : label s l f A = label s l f B := by
  have sub {X Y : Datum d e h} {t : Changes3 d e h} (ht : X.Admits Y t) :
      stamps s l X ⊆ stamps s l Y := by
    rintro z ⟨C,u,hc,hu,hz⟩
    exact ⟨C,_,hc,hu.trans ht,hz⟩
  rw [label,label,Set.Subset.antisymm (sub hg) (sub hg.symm)]

theorem stamps_eq (act : Action s M) (ha : A.s = s) (hw : w.Fits A.S A.B) :
    stamps s l A = {z | z ∈ tags h M l w} := by
  ext z
  constructor
  · rintro ⟨B,⟨P,Q,Z⟩,hb,hg,rfl⟩
    obtain ⟨x,hx,hq,hg',_⟩ := act.matches hb ha hg
    exact mem_tags.mpr ⟨x,hx,((low_mark hg' l).trans
      (tag_eq (a := low A) hw (act.valid _ hx).p hq l)).symm⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_tags.mp hz
    have he (y) : pick e x.2 (quad s y) = quad A.s (pick d x.1 y) := by
      rw [ha]
      exact (act.valid x hx).quad_eq y
    obtain ⟨V,Z,hg⟩ := lift_parent s A _ _ he
    exact ⟨datum V,_,rfl,hg,(low_mark hg l).trans
      (tag_eq (a := low A) hw (act.valid x hx).p (act.valid x hx).q l)⟩

def largest : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (largest xs)

theorem greatest (xs : List ℕ) : IsGreatest (insert 0 {z | z ∈ xs}) (largest xs) := by
  induction xs with
  | nil => simp [IsGreatest,largest,upperBounds]
  | cons x xs ih =>
    obtain ⟨hm,hb⟩ := ih
    constructor
    · simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,List.mem_cons,largest] at hm ⊢
      rcases le_total x (largest xs) with h|h
      · rw [max_eq_right h]
        tauto
      · exact Or.inr (Or.inl (max_eq_left h))
    · intro z hz
      simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,List.mem_cons] at hz
      rcases hz with rfl|rfl|hz
      · exact Nat.zero_le _
      · exact le_max_left _ _
      · exact (hb (Set.mem_insert_of_mem _ hz)).trans (le_max_right _ _)

theorem label_of_wire (act : Action s M) (ha : A.s = s) (hw : w.Fits A.S A.B)
    (l : Rays) (f : ℕ → ℕ) : label s l f A = f (largest (tags h M l w)) := by
  rw [label,stamps_eq act ha hw,(greatest _).csSup_eq]

#print axioms label_eq
#print axioms label_of_wire

end Gruppen2048.Binary.Fourth.Layer.Root
