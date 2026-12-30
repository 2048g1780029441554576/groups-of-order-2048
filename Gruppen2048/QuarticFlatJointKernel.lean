module

public import Gruppen2048.QuarticFlatJointMatrix

/-! The auxiliary rows are unique, so each accepted solution contributes one kernel vector. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

variable {d e r k : ℕ} {g : BasisChange d} {X : Floor d r} {Q : Rows d k}
    {M : Marks d k} {H : BasisChange r} {K : BasisChange k} {S : Vec r →ₗ[F] Vec k}
    {q : Coeffs r}

open Incidence Module

variable {C : Covec d} {t : Term k}

abbrev Accepted (g : BasisChange d) (C : Covec d) (X : Floor d r) (K : BasisChange k)
    (M : Marks d k) (t : Term k) :=
  {z : Solutions g C X K M // Accept (small z) (big z) t}

noncomputable def completeRow (hc : C ≠ 0) (u : Accepted g C X K M t) :
    LinearMap.ker (matrix g C X K M t) := by
  let z := u.val
  let Q := z.val.1
  let h := (unique_row hc (markArray M Q)).mp z.property.2.1
  let f : Fin t.rows.length → X.val := fun i =>
    ⟨Q (t.rows.get i),u.property.1 _ (List.get_mem _ _)⟩
  let l : Fin k → X.val := fun i =>
    ⟨defect g K Q (unit i),(congruent_units _ _ _ _).mp z.property.1 i⟩
  exact ⟨(⟨Q t.x,u.property.2⟩,f,l,z.val.2,h.exists.choose,Q),
    (matrix_ker K _).mpr ⟨rfl,fun _ => rfl,fun _ => rfl,z.property.2.2,h.exists.choose_spec⟩⟩

theorem term_card (hc : C ≠ 0) (g : BasisChange d) (X : Floor d r) (K : BasisChange k)
    (M : Marks d k) (t : Term k) :
    Nat.card (Accepted g C X K M t) = Nat.card (LinearMap.ker (matrix g C X K M t)) := by
  apply Nat.card_congr
  apply Equiv.ofBijective (completeRow hc)
  constructor
  · intro u v h
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg (fun z => z.val.2.2.2.2.2) h)
      (congrArg (fun z => z.val.2.2.2.1) h)))
  rintro ⟨⟨x,b,c,z,q,Q⟩,hz⟩
  obtain ⟨hx,hb,hl,he,hq⟩ := (matrix_ker K _).mp hz
  have hh : Congruent g X Q K := (congruent_units _ _ _ _).mpr fun i =>
    (hl i).symm ▸ (c i).property
  have ht : partialLaw C (expand (markArray M Q)) := by
    obtain ⟨w,hw⟩ := exists_dual_eq_one C hc
    have hu := (lawMap_ker _).mp (LinearMap.mem_ker.mpr hq)
    change tensorLaw (expansion d (markArray M Q + fixedCol (C,0) q)) at hu
    rw [map_add] at hu
    exact ((full_iff hw (expand_inside _) _).mp hu).1
  let s : Solutions g C X K M := ⟨(Q,z),hh,ht,he⟩
  have ha : Accept (small s) (big s) t := by
    refine ⟨fun y hy => ?_,show Q t.x ∈ supportSpace g C M from hx.symm ▸ x.property⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
    exact show Q (t.rows.get i) ∈ X.val from (hb i).symm ▸ (b i).property
  let u : Accepted g C X K M t := ⟨s,ha⟩
  have hr := (unique_row hc (markArray M Q)).mp ht
  refine ⟨u,Subtype.ext (Prod.ext (Subtype.ext hx) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl
    (Prod.ext (hr.unique hr.exists.choose_spec hq) rfl)))))⟩
  · exact funext fun i => Subtype.ext (hb i)
  exact funext fun i => Subtype.ext (hl i)

end Gruppen2048.Binary.Fourth.Flat.Joint
