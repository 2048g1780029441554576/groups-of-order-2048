module

public import Gruppen2048.LayerRootShort
public import Gruppen2048.LayerRootLift
public import Gruppen2048.LayerOrbRestrict

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

open Third.Wide.Three

variable {r n d e h k : ℕ} {s : Family (r+n) e} {M N : List PQ} {l : Rays}

structure Scope (r n : ℕ) {e : ℕ} (s : Family (r+n) e) (M : List PQ) : Prop where
  moves : Action s M
  supp : Supported (coords r n) s
  covers : ∀ P ∈ Third.Wide.parent s, ∃ x ∈ M,
    ∀ v, (coords r n (P v)).1 = (coords r n (pick (r+n) x.1 v)).1
  shape : ∀ x ∈ M, pick (r+n) x.1 = block (coords r n) (mat r (x.1.take r)) 1 0

theorem scope {cs : List (List ℕ)} (hc : Table2 (crossMap s) cs)
    (hu : Upper (r := r) (n := n) s) (M : List PQ)
    (hg : M.all (good (r+n) e cs) = true) (hs : M.all (shortOk r n) = true)
    (hn : (M.map Prod.fst).Nodup)
    (hb : Nat.card (Third.Wide.parent s) ≤ M.length * (frames n n * 2^(r*n))) :
    Scope r n s M := by
  let := finite_basis r
  have act := Root.short hc hu M hg hs hn hb
  have form (x) (hx : x ∈ M) : pick (r+n) x.1 =
      block (coords r n) (mat r (x.1.take r)) 1 0 := by
    have hh := List.all_eq_true.mp hs _ hx
    simp only [shortOk,Bool.and_eq_true,decide_eq_true_eq] at hh
    apply pick_eq
    conv_rhs => rw [hh.2]
    exact enc_extend hh.1
  let f (i : Fin M.length) : TopGroup (r := r) (n := n) s :=
    ⟨mat r ((M.get i).1.take r),by
      change block (coords r n) _ 1 0 ∈ Third.Wide.parent s
      rw [← form _ (M.get_mem i)]
      exact (middle_match_iff _ _ _).mpr ⟨_,(act.valid _ (M.get_mem i)).quad_eq⟩⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh := (act.valid _ (M.get_mem i)).p
    have eq : pick (r+n) (M.get i).1 = pick (r+n) (M.get j).1 := by
      rw [form _ (M.get_mem i),form _ (M.get_mem j),show mat r ((M.get i).1.take r) =
          mat r ((M.get j).1.take r) from congrArg Subtype.val he]
    rw [eq] at hh
    have hu := enc_unique hh (act.valid _ (M.get_mem j)).p
    exact Fin.ext (congrArg (@Fin.val (M.map Prod.fst).length)
      (List.nodup_iff_injective_get.mp hn
        (a₁ := ⟨i.val,by simpa using i.isLt⟩) (a₂ := ⟨j.val,by simpa using j.isLt⟩)
        (by simpa using hu)))
  have ht := block_data hu (hb.trans (Nat.mul_le_mul_right _ (by
    simpa using Nat.card_le_card_of_injective f hi)))
  have hz : Nat.card (TopGroup (r := r) (n := n) s) ≤ Nat.card (Fin M.length) := by
    rw [Nat.card_fin]
    have hn' : 0 < frames n n * 2^(r*n) := by
      rw [← lower_card]
      let := finite_basis n
      exact Nat.card_pos
    exact Nat.le_of_mul_le_mul_right ((top_card_le hu).trans hb) hn'
  refine ⟨act,hu,?_,form⟩
  intro P hP
  obtain ⟨a,ha⟩ := (ht.iff P).mp hP
  obtain ⟨i,rfl⟩ := saturate f hi hz a
  exact ⟨_,M.get_mem i,fun v => by rw [form _ (M.get_mem i),block_apply,ha]⟩

theorem fixed_high {A : Datum d e h} {b : Next A k} {w : Wire} {y : PQ}
    (hf : w.Fits b.T b.C) (hy : Lift A y)
    (ht : accepts d h k w y (y.1,units k) = true) :
    Link ⟨A,b⟩ ⟨A,b⟩ (pick d y.1) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.beq_eq] at ht
  have hm : (high ⟨A,b⟩).Maps (high ⟨A,b⟩) (pick d y.1).toLinearMap (pick h y.2).toLinearMap
      (1 : First k).toLinearMap := by
    apply (Ops.maps_iff ..).mpr
    constructor
    · intro j
      have hh := congrArg (unpack k) (ht.2 j.val j.isLt).1
      rw [(units_ok k).apply,← hf.sq.eq j,hf.sq.apply,← hy.z.2.2 j] at hh
      exact fun i => congrFun hh i
    · intro i j
      have hh := congrArg (unpack k) ((ht.2 j.val j.isLt).2 i.val i.isLt)
      rw [(units_ok k).apply,← hf.act.eq i j,hf.act.apply,← hy.p.2.2 i,← hy.z.2.2 j] at hh
      exact fun z => congrFun hh z
  obtain ⟨Q,hQ⟩ := hy.admits
  exact ⟨Q,_,MulEquiv.refl _,hQ,fun z => congrArg Multiplicative.ofAdd (hm.1 z),
    fun x z => congrArg Multiplicative.ofAdd (hm.2 x z)⟩

#print axioms scope
#print axioms fixed_high

end Gruppen2048.Binary.Fourth.Layer.Big
