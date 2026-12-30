module

public import Gruppen2048.CubicWideTreeBits
public import Gruppen2048.CubicUnpack

/-! Summing over a complement uses one extension for each coset.
The provided basis of the complement is checked together with the old rows. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Moment.Tree

open Gruppen2048.Binary.Third.Interval Pairing

variable {d e h n : ℕ} {ws ks : List ℕ}

theorem mem_space (ws : List ℕ) (x : Mats e h) :
    x ∈ space h e ws ↔ ∃ r : Fin (2^ws.length), squareOf h e (applyBits ws r.val) = x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨r,hr,rfl⟩ := (mem_spanOf _ _).mp hy
    exact ⟨⟨r,hr⟩,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_,(mem_spanOf _ _).mpr ⟨r.val,r.isLt,rfl⟩,rfl⟩

def combine (h e : ℕ) (ws ks : List ℕ)
    (z : Fin (2^ws.length) × Fin (2^ks.length)) : Mats e h :=
  squareOf h e (applyBits ws z.1.val) + squareOf h e (applyBits ks z.2.val)

theorem combine_bijective (hb : GoodMatrix (h*e) (ws ++ ks)) :
    Function.Bijective (combine h e ws ks) := by
  have hc : Module.finrank F (Mats e h) = h*e :=
    (decode h e).finrank_eq.symm.trans (finrank_vec_frames _)
  have he : space h e ws ⊔ space h e ks = ⊤ := by
    rw [← space_append]
    apply Submodule.eq_top_of_finrank_eq
    rw [space_rank hb.2.1,hb.2.2,hc]
  apply (Nat.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro y
    have hy : y ∈ space h e ws ⊔ space h e ks := he.symm ▸ Submodule.mem_top
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨i,rfl⟩ := (mem_space ws u).mp hu
    obtain ⟨j,rfl⟩ := (mem_space ks v).mp hv
    exact ⟨(i,j),rfl⟩
  · rw [Nat.card_prod,Nat.card_fin,Nat.card_fin,← pow_add,← List.length_append,hb.1,
      ← Nat.card_congr (decode h e).toEquiv,
      ← Nat.card_congr (Equiv.ofBijective _ (unpack_bijective (h*e))),Nat.card_fin]

theorem add_same {W : Submodule F (Mats e h)} {u : Mats e h} (hu : u ∈ W) (x : Mats e h) :
    W ⊔ Submodule.span F {u+x} = W ⊔ Submodule.span F {x} := by
  apply le_antisymm
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact Submodule.mem_sup.mpr ⟨u,hu,x,Submodule.subset_span (by simp),rfl⟩
  · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact Submodule.mem_sup.mpr ⟨-u,W.neg_mem hu,u+x,Submodule.subset_span (by simp),
      neg_add_cancel_left _ _⟩

def reps (ks : List ℕ) := (List.range (2^ks.length)).map (applyBits ks)

theorem grow_split (S : Mats e h) (hb : GoodMatrix (h*e) (ws ++ ks)) :
    grow d S (n+1) (space h e ws) =
      2^ws.length * ((reps ks).map fun x => grow d S n (space h e (x::ws))).sum := by
  classical
  let : Fintype (Mats e h) := Fintype.ofFinite _
  let eqv := Equiv.ofBijective _ (combine_bijective (h := h) (e := e) hb)
  rw [grow,finsum_eq_sum_of_fintype,← eqv.sum_comp
    (fun x => grow d S n (space h e ws ⊔ Submodule.span F {x})),Fintype.sum_prod_type]
  conv_rhs => rw [← Fintype.card_fin (2^ws.length),← Finset.card_univ,← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reps,List.map_map,← sum_range_list,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := (mem_space (h := h) (e := e) ws _).mpr ⟨i,rfl⟩
  change grow d S n (_ ⊔ Submodule.span F {(squareOf h e (applyBits ws i.val) +
    squareOf h e (applyBits ks j.val))}) = grow d S n (space h e (applyBits ks j.val :: ws))
  rw [add_same hi,space_cons]

#print axioms grow_split

end Gruppen2048.Binary.Third.Moment.Tree
