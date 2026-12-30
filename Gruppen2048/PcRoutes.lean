module

public import Gruppen2048.PcSeparate

/-!
Nachweis der Verschiedenheit, gruppiert nach Elternquotienten. Nur für
Vertreter desselben Elternteils werden numerische Invarianten benötigt.
-/

@[expose] public section

namespace Gruppen2048.PC

def DistinctAt (p : List ℕ) (r s : Code) : Prop :=
  ∀ {G : Type} [Group G] [Finite G], HasShape G p → HasCode G r → HasCode G s → False

def Reports (p : List ℕ) (r : Code) (children : List Code) : Prop :=
  ∀ {G : Type} [Group G] [Finite G], HasShape G (p ++ [1]) →
    ∀ s ∈ children, HasCode G s → HasCode (G ⧸ series G p.length) r

inductive Routes (p : List ℕ) : List Code → List Code → Prop
  | nil : Routes p [] []
  | cons {r : Code} {xs ys rs : List Code} (h : Reports p r xs) (hs : xs.Pairwise Apart)
      (ht : Routes p rs ys) : Routes p (r::rs) (xs ++ ys)

variable {p : List ℕ} {r : Code} {cs ds : List Code} {t : Code → ℕ → Bool}

theorem Stage.reports (h : Stage p t cs) (hr : r ∈ cs)
    (hl : ∀ s ∈ ds, LiftOf r s) : Reports p r ds := by
  obtain ⟨H,_,hh,hc⟩ := h.sound r hr
  intro G inst fin hg s hs hp
  exact HasCode.parent_of_lift hg (h.ready _ hr).1 hh hc (hl _ hs) hp

theorem Routes.parent (h : Routes p cs ds)
    {G : Type} [Group G] [Finite G] (hg : HasShape G (p ++ [1]))
    {s : Code} (hs : s ∈ ds) (hp : HasCode G s) :
    ∃ r ∈ cs, HasCode (G ⧸ series G p.length) r := by
  induction h with
  | nil => contradiction
  | @cons r xs ys rs h _ _ ih =>
    rcases List.mem_append.mp hs with hm | hm
    · exact ⟨r,List.mem_cons_self,h hg _ hm hp⟩
    · obtain ⟨a,ha,hpa⟩ := ih hm
      exact ⟨a,List.mem_cons_of_mem _ ha,hpa⟩

theorem Routes.distinct (h : Routes p cs ds) (hc : cs.Pairwise (DistinctAt p)) :
    ds.Pairwise (DistinctAt (p ++ [1])) := by
  induction h with
  | nil => exact .nil
  | @cons r xs ys rs hr ha ht ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hc
    apply List.pairwise_append.mpr
    refine ⟨ha.imp ?_, ih h2, ?_⟩
    · intro a b hab G inst fin _ hx hy
      exact hab hx hy
    · intro x hx y hy G inst fin hg px py
      obtain ⟨s,hs,hq⟩ := ht.parent hg hy py
      exact h1 s hs hg.parent (hr hg _ hx px) hq

theorem initialDistinct : base22s.Pairwise (DistinctAt [2,2]) := by
  apply List.pairwise_map.mpr
  have hn : ([7,5,1] : List ℕ).Nodup := by decide
  apply List.Pairwise.imp_of_mem _ hn
  intro v w hv hw hne G inst fin hg hp hq
  exact hne (Base22.unique hv hw hp hq)

theorem Stage.count_eq (h : Stage p t cs) (hp : ∀ x ∈ p, 0 < x) (hs : p.sum = 11)
    (hd : cs.Pairwise (DistinctAt p)) : profileCount p = cs.length := by
  have valid (G : Type) [Group G] {r : Code} (hr : r ∈ cs) (hc : HasCode G r) :
      HasShape G p := by
    obtain ⟨H,_,hh,hq⟩ := h.sound _ hr
    obtain ⟨e⟩ := hq.equiv hc
    exact hh.iso e
  apply count_eq_codes p cs hp hs h.cover h.sound
  · apply List.Pairwise.imp_of_mem _ hd
    intro r s hr _ he e
    subst s
    obtain ⟨H,_,hh,hq⟩ := h.sound _ hr
    have := (Classical.choose_spec hq).finite
    exact he hh hq hq
  · intro G inst r s hr hs' h1 h2
    have := (Classical.choose_spec h1).finite
    have hg := valid G hr h1
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs'
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (List.pairwise_iff_getElem.mp hd i j hi hj hij hg h1 h2).elim
    · subst j; rfl
    · exact (List.pairwise_iff_getElem.mp hd j i hj hi hij hg h2 h1).elim

end Gruppen2048.PC
