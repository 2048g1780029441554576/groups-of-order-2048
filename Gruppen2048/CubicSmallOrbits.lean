module

public import Gruppen2048.CubicWideDescent
public import Gruppen2048.CubicSmallTotals

/-! Class trees for the entire parent group, including the case of no
inactive coordinates. The upper bound and the disjoint trees give equality. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Wide.Three Support

variable {d e : ℕ} {s : Family d e}

theorem top_zero (s : Family d e) : TopGroup (r := d) (n := 0) s = parent s := by
  have he (P : First d) : topHom d 0 P = P := by
    refine LinearEquiv.ext fun x => (coords d 0).injective ?_
    change coords d 0 (block (coords d 0) P 1 0 x) = _
    rw [block_apply]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  apply SetLike.ext
  intro P
  change topHom d 0 P ∈ parent s ↔ _
  rw [he]

def Generators (s : Family d e) (gs : Gens) : Prop :=
  ∀ g ∈ gs, ∃ a : parent s, Encodes a.val g.1 ∧ Encodes a.val⁻¹ g.2

open scoped Classical in
noncomputable def atElement (s : Family d e) (h : ℕ) (P : First d) : ℕ :=
  if hp : P ∈ parent s then parentScore h ⟨P,hp⟩ else 0

theorem at_val (h : ℕ) (a : parent s) : atElement s h a.val = parentScore h a := by
  rw [atElement, dite_eq_left a.property]

theorem tree {gs : Gens} (hg : Generators s gs) (h : ℕ) (c : Cls)
    (a : parent s) (ha : Encodes a.val c.as) :
    ∀ y ∈ c.all d gs, ∃ b : parent s, Encodes b.val y ∧
      atElement s h b.val = parentScore h a := by
  have ht : GensOk (r := d) (n := 0) s gs := by
    unfold GensOk
    rw [top_zero]
    exact hg
  have hf : ∀ x a : TopGroup (r := d) (n := 0) s,
      atElement s h (x.val*a.val*x.val⁻¹) = atElement s h a.val := by
    rw [top_zero]
    intro x p
    change atElement s h (x*p*x⁻¹).val = _
    rw [at_val, at_val]
    exact parentScore_conj h _ _ (isConj_iff.mpr ⟨x,rfl⟩).symm
  have hv : ∀ y ∈ [c.as], ∃ b : TopGroup (r := d) (n := 0) s,
      Encodes b.val y ∧ atElement s h b.val = parentScore h a := by
    rw [top_zero]
    exact fun y hy => ⟨a,(List.mem_singleton.mp hy) ▸ ha,at_val _ _⟩
  have hx := grow_ok ht (atElement s h) hf (parentScore h a) c.sp [c.as] hv
  rw [top_zero] at hx
  exact hx

theorem same_encoding {a : First d} {u v : List ℕ}
    (hu : Encodes a u) (hv : Encodes a v) : u = v := by
  refine List.ext_getElem (hu.1.trans hv.1.symm) fun i hi hj => ?_
  have h : i < d := lt_of_lt_of_eq hi hu.1
  have he := (hu.2.2 ⟨i,h⟩).symm.trans (hv.2.2 ⟨i,h⟩)
  change unpack d u[i]! = unpack d v[i]! at he
  rw [getElem!_pos u i hi, getElem!_pos v i hj] at he
  exact unpack_inj (hu.2.1 _ (List.getElem_mem hi)) (hv.2.1 _ (List.getElem_mem hj)) he

theorem all_scores (s : Family d e) (h : ℕ) (L : List (List ℕ))
    (hm : ∀ y ∈ L, ∃ a : parent s, Encodes a.val y)
    (hn : L.Nodup) (hc : Nat.card (parent s) ≤ L.length) :
    parentMass s h = (L.map (atElement s h ∘ pick d)).sum ∧ Nat.card (parent s) = L.length := by
  let := Fintype.ofFinite (parent s)
  choose f hf using fun i : Fin L.length => hm _ (L.get_mem i)
  have hi : Function.Injective f := by
    intro i j he
    have hu := hf i
    rw [he] at hu
    exact (List.nodup_iff_injective_get.mp hn) (same_encoding hu (hf j))
  have he : Nat.card (parent s) = L.length :=
    Nat.le_antisymm hc ((Nat.card_fin _).symm.trans_le (Nat.card_le_card_of_injective f hi))
  have hb : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,(Nat.card_fin _).trans he.symm⟩
  refine ⟨?_,he⟩
  rw [parentMass_scores, ← Equiv.sum_comp (Equiv.ofBijective f hb) (parentScore h),
    ← Fin.sum_univ_getElem]
  refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i => ?_
  rw [List.getElem_map]
  change parentScore h (f i) = atElement s h (pick d (L.get i))
  rw [pick_eq (hf i), at_val]

#print axioms tree
#print axioms all_scores

end Gruppen2048.Binary.Third.Small
