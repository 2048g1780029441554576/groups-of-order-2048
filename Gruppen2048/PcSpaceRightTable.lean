module

public import Gruppen2048.PcSpaceListRank
public import Gruppen2048.PcSpaceMove

/-! Eine vollständige Matrixfamilie ohne Einschränkung an ihre erste Spalte. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {d n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

structure RightTable (d n : ℕ) (ms gens : List (List ℕ)) (route : List (ℕ × ℕ)) : Prop where
  pos : 0 < n
  len : ms.length = n
  valid : ms.all (matrixValid d) = true
  start : ms[0]! = (List.range d).map (fun i => 2^i)
  genlen : ∀ g ∈ gens, g.length = d
  path : routeCheck n ms gens route = true
  right : ∀ g ∈ gens, ∃ p q, rightCheck n ms g p q = true

namespace RightTable

variable (h : RightTable d n ms gens route)
include h

theorem identity : bitMap d ms[0]! = LinearMap.id := by
  rw [h.start,bitMap_ident]

theorem has_id : ∃ i, family d n ms i = LinearMap.id :=
  ⟨⟨0,h.pos⟩,h.identity⟩

theorem line (i : Fin n) : matrixValid d ms[i.val]! = true := by
  exact List.all_eq_true.mp h.valid _ (route_entry_mem (h.len.symm ▸ i.isLt : i.val < ms.length))

theorem perm_gen {g : List ℕ} (hg : g ∈ gens) :
    permutes (family d n ms) (bitMap d g) := by
  obtain ⟨p,q,hpq⟩ := h.right g hg
  exact rightCheck_perm h.len h.valid (h.genlen _ hg) hpq

theorem perm_all (j : Fin n) :
    permutes (family d n ms) (family d n ms j) :=
  route_induct_comp h.len h.valid h.genlen h.identity h.path
    (permutes (family d n ms)) (permutes.id _)
    (fun _ _ => permutes.comp) (fun _ hg => h.perm_gen hg) j

theorem inj (i : Fin n) : Function.Injective (family d n ms i) :=
  perm_injective h.has_id (h.perm_all i)

theorem uniform :
    ∃ t : Fin n → rightGroup (family d n ms), Uniform t ∧
      ∀ i, Encodes (t i).val ms[i.val]! := by
  obtain ⟨t,he,hp⟩ := rightGroup_table _ h.inj h.perm_all
  refine ⟨t,⟨?_,hp⟩,fun i => encodes_matrix (he i) (h.line i)⟩
  obtain ⟨i,hi⟩ := h.has_id
  refine ⟨i, Subtype.ext (LinearEquiv.ext (fun x => ?_))⟩
  exact LinearMap.congr_fun ((he i).trans hi) x

theorem carries {rs : PC.Code} {bs : List ℕ}
    (hgen : ∀ g ∈ gens, Carries rs bs (bitMap d g))
    (a : rightGroup (family d n ms)) : Carries rs bs a.val.toLinearMap := by
  obtain ⟨i,hi⟩ := rightGroup_rep _ h.has_id a
  rw [hi]
  exact route_induct_comp h.len h.valid h.genlen h.identity h.path
    (Carries rs bs) (Carries.id rs bs) (fun _ _ => Carries.comp) hgen i

end RightTable

end Gruppen2048.Binary.Space
