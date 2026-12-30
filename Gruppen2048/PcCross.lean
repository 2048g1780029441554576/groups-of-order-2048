module

public import Gruppen2048.PcEnumeration

/-!
Reduktion einer überdeckenden Liste über mehrere Eltern hinweg. Die Indizes
der Präsentationen können frei gewählt werden. Für jedes gestrichene
Element wird die Abbildung zu einem der verbleibenden Elemente geprüft.
-/

@[expose] public section

namespace Gruppen2048.PC

def Witness.cross (f : ℕ → Code) (reps : List ℕ) (w : Witness) : Bool :=
  reps.contains w.dst && ((f w.src).length == (f w.dst).length) &&
    isMap (f w.src) (f w.dst) w.images && covers (f w.dst) w.images w.pre

def Batch.cross (f : ℕ → Code) (ids : List ℕ) (c : Batch) : Bool :=
  c.reps.all (ids.contains ·) && c.maps.all (Witness.cross f c.reps) &&
    ids.all fun b => c.reps.contains b || c.maps.any (fun w => w.src == b)

variable {f : ℕ → Code} {ids : List ℕ} {c : Batch} {p : List ℕ}

theorem Batch.subset (h : c.cross f ids = true) {r : Code} (hr : r ∈ c.reps.map f) :
    r ∈ ids.map f := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  simp only [cross, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact List.mem_map.mpr ⟨i,h.1.1 i hi,rfl⟩

theorem Batch.exhausts (h : c.cross f ids = true) (hc : Exhausts p (ids.map f))
    (hs : ∀ r ∈ ids.map f, Realizes r) : Exhausts p (c.reps.map f) := by
  intro G inst fin hg
  obtain ⟨r,hr,xs,hp⟩ := hc G hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  simp only [cross, Witness.cross, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  rcases h.2 i hi with hm | ⟨w, hw, rfl⟩
  · exact ⟨_,List.mem_map.mpr ⟨i,hm,rfl⟩,xs,hp⟩
  · obtain ⟨⟨⟨hd,hl⟩,hm⟩,hsurj⟩ := h.1.2 w hw
    obtain ⟨H,_,zs,hq⟩ := hs _ (List.mem_map.mpr ⟨w.dst,h.1.1 _ hd,rfl⟩)
    obtain ⟨e,_⟩ := hp.exists_mulEquiv_of_covers hq hl hm hsurj
    exact ⟨_,List.mem_map.mpr ⟨w.dst,hd,rfl⟩,_,hq.map_equiv e.symm⟩

end Gruppen2048.PC
