module

public import Gruppen2048.CubicWideProducts
public import Gruppen2048.CubicCoeffWords
public import Gruppen2048.CubicSolveRows
public import Gruppen2048.CubicPlanesId
public import Gruppen2048.CubicReframe

/-! A four-tuple of linear forms on V is a map V → 𝔽₂⁴. Its orbit under
changes on V is determined by its image. A list of only 67 test maps
therefore suffices in every dimension at least four. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide

open Pairing Gruppen2048.Binary.Third.Interval

variable {d m h : ℕ} {ps : Places}

theorem four_card : Nat.card (Submodule F (Vec 4)) = 67 := by
  let dim : Submodule F (Vec 4) → Fin 5 := fun E =>
    ⟨Module.finrank F E, Nat.lt_succ_of_le
      (E.finrank_le.trans_eq (finrank_vec_frames 4))⟩
  have hc (i : Fin 5) : Nat.card {E // dim E = i} = frames 4 i.val / frames i.val i.val := by
    have hh := planes_id (V := Vec 4) i.val
      ((Nat.le_of_lt_succ i.isLt).trans_eq (finrank_vec_frames 4).symm)
    rw [finrank_vec_frames] at hh
    rw [← hh]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun E => ?_
    exact ⟨fun h => ⟨stable_id E,congrArg Fin.val h⟩,fun h => Fin.ext h.2⟩
  rw [card_total_fibers dim]
  simp only [hc,Fin.sum_univ_succ]
  decide +kernel

/-- Equality of spans as a check on the rank of the concatenation. -/
def same (n : ℕ) (u v : List ℕ) : Bool :=
  boundedRank n u == boundedRank n v && boundedRank n (u ++ v) == boundedRank n u

theorem same_iff {V : Type} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (C : V ≃ₗ[F] Vec m) (u v : List ℕ) :
    same m u v = true ↔ Submodule.span F (vectors C u) = Submodule.span F (vectors C v) := by
  simp only [same,Bool.and_eq_true,beq_iff_eq,vectors_rank C]
  rw [vectors_append C u v,Submodule.span_union]
  constructor
  · rintro ⟨h,h'⟩
    exact (Submodule.eq_of_le_of_finrank_eq le_sup_left h'.symm).trans
      (Submodule.eq_of_le_of_finrank_eq le_sup_right (h.symm.trans h'.symm)).symm
  · intro he
    rw [he,sup_idem]
    exact ⟨rfl,rfl⟩

def colSpace (u : List ℕ) := Submodule.span F (values 4 u)

theorem same_col (u v : List ℕ) : same 4 u v = true ↔ colSpace u = colSpace v := by
  have hv (xs : List ℕ) : vectors (LinearEquiv.refl F (Vec 4)) xs = values 4 xs := by
    ext x
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  rw [same_iff (LinearEquiv.refl F (Vec 4)),hv,hv]
  rfl

def separate : List (List ℕ) → Bool
  | [] => true
  | u :: us => us.all (fun v => !same 4 u v) && separate us

theorem separate_nodup (us : List (List ℕ)) (hs : separate us = true) :
    (us.map colSpace).Nodup := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [separate,Bool.and_eq_true,List.all_eq_true] at hs
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hs.2⟩
    intro hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    have h := hs.1 v hv
    rw [(same_col u v).mpr he.symm] at h
    contradiction

theorem cover_four (us : List (List ℕ)) (hn : us.length = 67) (hs : separate us = true)
    (W : Submodule F (Vec 4)) : ∃ cs ∈ us, colSpace cs = W := by
  classical
  let := Fintype.ofFinite (Submodule F (Vec 4))
  have hu : (us.map colSpace).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup (separate_nodup us hs),List.length_map,hn,
      ← Nat.card_eq_fintype_card,four_card]
  exact List.mem_map.mp (List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ W))

def row (cs : List ℕ) (i : ℕ) : ℕ := pack (fun c => c.testBit i) cs

noncomputable def form (d : ℕ) (cs : List ℕ) (i : ℕ) : Covec d :=
  covecOfVec (unpack d (row cs i))

noncomputable def fourMap (d : ℕ) (cs : List ℕ) : Vec d →ₗ[F] Vec 4 :=
  LinearMap.pi fun i => form d cs i.val

theorem fourMap_unit {cs : List ℕ} (hc : cs.length = d) (i : Fin d) :
    fourMap d cs (unit i) = unpack 4 cs[i.val]! := by
  have hi : i.val < cs.length := hc.symm ▸ i.isLt
  funext j
  change covecOfVec (unpack d (row cs j.val)) (unit i) = _
  rw [covecOfVec_unit,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  simp only [unpack,row,pack_bit _ hi,Option.getD_some,List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]

theorem fourMap_range {cs : List ℕ} (hc : cs.length = d) :
    LinearMap.range (fourMap d cs) = colSpace cs := by
  have hr : values 4 cs = Set.range (fun i : Fin d => fourMap d cs (unit i)) := by
    simp only [fourMap_unit hc,← rows_values hc]
    ext x
    exact List.mem_map.symm
  rw [colSpace,hr]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v,rfl⟩
    rw [← vec_units v,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_range_self _ _

def products (ps : Places) (cs : List ℕ) : List ℕ :=
  [productWord ps (row cs 0) (row cs 1), productWord ps (row cs 2) (row cs 3)]

theorem move_products (hp : GoodPlaces d m ps) (a : Base d 2 h) (hh : 2 ≤ h)
    (us : List (List ℕ)) (hn : us.length = 67) (hs : separate us = true)
    (hl : ∀ cs ∈ us, cs.length = d) :
    ∃ cs ∈ us, ∃ P : First d, movedSpace P a.E =
      Submodule.span F (vectors (coeffCodec hp) (products ps cs)) := by
  obtain ⟨l,b,k,c,he⟩ := a.products hh
  let A : Vec d →ₗ[F] Vec 4 := LinearMap.pi ![l,b,k,c]
  obtain ⟨cs,hcs,hr⟩ := cover_four us hn hs (LinearMap.range A)
  have hc := hl cs hcs
  obtain ⟨P,hP⟩ := reframe (fourMap d cs) A ((fourMap_range hc).trans hr)
  have ht (i : Fin 4) : pullForm P (![l,b,k,c] i) = form d cs i.val := by
    refine LinearMap.ext fun x => ?_
    have hx := congrFun (hP (P.symm x)) i
    rw [LinearEquiv.apply_symm_apply] at hx
    exact hx.symm
  have hw (i j : Fin 4) :
      coeffCodec hp (changeCoeffs P 1 (productCol (![l,b,k,c] i) (![l,b,k,c] j))) =
        unpack m (productWord ps (row cs i.val) (row cs j.val)) := by
    have hcode (z : Fin 4) : covecCode (form d cs z.val) = row cs z.val :=
      covecCode_ofVec (by rw [← hc]; exact pack_bound _ _)
    change coeffCodec hp (changeColumns P 1 _) = _
    rw [change_productCol,ht,ht,← productWord_eq hp,hcode,hcode]
  refine ⟨cs,hcs,P,?_⟩
  rw [he,movedSpace,Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
  apply congrArg (Submodule.span F)
  have h1 : coeffCodec hp (changeCoeffs P 1 (productCol l b)) =
      unpack m (productWord ps (row cs 0) (row cs 1)) := hw 0 1
  have h2 : coeffCodec hp (changeCoeffs P 1 (productCol k c)) =
      unpack m (productWord ps (row cs 2) (row cs 3)) := hw 2 3
  ext x
  simp only [vectors,products,List.mem_cons,List.not_mem_nil,or_false,Set.mem_ofPred_eq,
    or_and_right,exists_or,exists_eq_left,← h1,← h2,(coeffCodec hp).injective.eq_iff,
    Set.mem_insert_iff,Set.mem_singleton_iff]

end Gruppen2048.Binary.Third.Wide
