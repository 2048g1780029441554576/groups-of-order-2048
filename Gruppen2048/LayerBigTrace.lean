module

public import Gruppen2048.LayerBigSplit

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {r n h k : ℕ} {v : Wire} {l : Rays} {N N' : List PQ} {xs ys zs : List Mat}

theorem select_append (ha : select r n h k v l N xs = true)
    (hb : select r n h k v l N' ys = true) :
    select r n h k v l (N ++ N') (xs ++ ys) = true := by
  simp only [select,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_append,
    Bool.or_eq_true,decide_eq_true_eq] at *
  constructor
  · intro y hy
    rcases hy with hy|hy
    · exact (ha.1 y hy).imp_right Or.inl
    · exact (hb.1 y hy).imp_right Or.inr
  · intro a ha'
    rcases ha' with hy|hy
    · obtain ⟨x,hx,hxy⟩ := ha.2 a hy
      exact ⟨x,.inl hx,hxy⟩
    · obtain ⟨x,hx,hxy⟩ := hb.2 a hy
      exact ⟨x,.inr hx,hxy⟩

abbrev SameCols (xs ys : List Mat) :=
  (xs.all fun a => decide (a ∈ ys)) = true ∧ (ys.all fun a => decide (a ∈ xs)) = true

theorem select_reorder (ha : select r n h k v l N xs = true) (hc : SameCols xs ys) :
    select r n h k v l N ys = true := by
  simp only [SameCols,select,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,decide_eq_true_eq] at *
  exact ⟨fun y hy => (ha.1 y hy).imp_right (hc.1 _),fun a hy => ha.2 a (hc.2 _ hy)⟩

theorem cap_cons {p : Cap × Shape r n} {ps : List (Cap × Shape r n)}
    (hp : select r n h k p.1.w l N p.2.cols = true)
    (hs : ps.all (fun a => select r n h k a.1.w l N a.2.cols) = true) :
    (p :: ps).all (fun a => select r n h k a.1.w l N a.2.cols) = true :=
  Bool.and_eq_true_iff.mpr ⟨hp,hs⟩

#print axioms select_append
#print axioms select_reorder


end Gruppen2048.Binary.Fourth.Layer.Big
