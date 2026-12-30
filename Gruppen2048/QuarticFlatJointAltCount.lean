module

public import Gruppen2048.QuarticFlatJointAltWords
public import Gruppen2048.QuarticFlatJointTranspose
public import Gruppen2048.QuarticFlatJointList

/-! Counting stable symplectic forms by a complete list of alternating column matrices. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {r : ℕ} {D : Bilinear r} {H : BasisChange r} {ds as : List ℕ}

def keeps (r : ℕ) (as ds : List ℕ) :=
  let hs := Wide.transpose r as
  (List.range r).all fun i => applyBits as (applyBits ds hs[i]!) == ds[i]!

theorem preserves_iff (H : BasisChange r) (D : Bilinear r) :
    Preserves H D ↔ ∀ i, Code.dual H (Code.coordinates r (D (H⁻¹ (unit i)))) =
      Code.coordinates r (D (unit i)) := by
  constructor
  · intro h i
    rw [Code.dual_apply]
    apply congrArg (Code.coordinates r)
    apply LinearMap.ext
    intro x
    have hh := h (H.symm (unit i)) (H.symm x)
    rw [H.apply_symm_apply,H.apply_symm_apply] at hh
    exact hh.symm
  intro h
  have he : (Code.pulled H).toLinearMap.comp (D.comp H.symm.toLinearMap) = D := by
    apply bil_ext
    intro i j
    have hh := h i
    rw [Code.dual_apply] at hh
    exact LinearMap.congr_fun ((Code.coordinates r).injective hh) (unit j)
  intro x y
  have hh := LinearMap.congr_fun (LinearMap.congr_fun he (H x)) (H y)
  change D (H.symm (H x)) (H.symm (H y)) = _ at hh
  rw [H.symm_apply_apply,H.symm_apply_apply] at hh
  exact hh.symm

theorem keeps_iff (ha : Encodes (Code.dual H) as) (hd : altCols D ds) :
    keeps r as ds = true ↔ Preserves H D := by
  rw [preserves_iff]
  have he (i : Fin r) :
      applyBits as (applyBits ds (Wide.transpose r as)[i.val]!) = ds[i.val]! ↔
      Code.dual H (Code.coordinates r (D (H⁻¹ (unit i)))) = Code.coordinates r (D (unit i)) := by
    have hh : i.val < ds.length := by rw [hd.len]; exact i.isLt
    have hb : ds[i.val]! < 2^r := by rw [getElem!_pos ds i.val hh]; exact hd.bound _ (List.getElem_mem _)
    have h1 := hd.apply (v := H⁻¹ (unit i)) ((transpose_inv ha).2.2 i)
    have h2 : Code.coordinates r (D (unit i)) = unpack r ds[i.val]! := hd.unit_eq i
    rw [h1,h2,← ha.apply]
    exact ⟨congrArg (unpack r),unpack_inj (applyBits_lt ha.2.1 _) hb⟩
  simp only [keeps,List.all_eq_true,beq_iff_eq,List.mem_range]
  exact ⟨fun h i => (he i).mp (h i.val i.isLt),fun h x hx => (he ⟨x,hx⟩).mpr (h _)⟩

def sympCount (r : ℕ) (as : List ℕ) (ls : List (List ℕ)) :=
  (ls.map fun ds => if bitRank ds == r && keeps r as ds then 1 else 0).sum

structure AltList (r : ℕ) (ls : List (List ℕ)) : Prop where
  good : ls.all (altCheck r) = true
  sep : ls.Nodup
  size : 2 ^ Fintype.card (Edge r) ≤ ls.length

theorem symp_count (ha : Encodes (Code.dual H) as) {ls : List (List ℕ)} (hl : AltList r ls) :
    Nat.card (Symplectic H) = sympCount r as ls := by
  rw [symp_tally,sympCount]
  refine list_tally (fun D : Alt r => altCols D.val) (fun _ hx =>
    alt_exists (List.all_eq_true.mp hl.good _ hx)) (fun _ _ _ => alt_unique)
      hl.sep ((alt_bound _).trans hl.size) _ _ ?_
  intro D ds hd
  classical
  by_cases hh : Function.Injective D.val ∧ Preserves H D.val <;>
    simp [indicator,alt_inj hd,keeps_iff ha hd,hh]

set_option Elab.async false in
#print axioms symp_count

end Gruppen2048.Binary.Fourth.Flat.Joint
