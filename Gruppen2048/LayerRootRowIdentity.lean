module

public import Gruppen2048.LayerRootRowTools

/-! The identity representative fixes every cell and has no displacement.
This uses the same offset table and projected code test as general dispatch. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Symbol

open Third Third.Pairing Third.Support Third.Pairing.Fold Fast Packed Start Orb Probe

variable {d e h k m n l : ℕ} {A : Datum d e h} {r : Next A k}
    {G : Grid d k m} {g : Layout d} {B : Bank n} {seed : Seed r}
    {q0 : Fin l → ℕ} {sl : Fin l → List ℕ} {js : List ℕ}

def Anchor (G : Grid d k m) (seed : Seed r) (n l : ℕ) (tags : ℕ → List ℕ) (js : List ℕ) : Prop :=
  ∃ (u : Vec n → Lower r) (w : Vec l →ₗ[F] Rest r),
    Function.Bijective (fun i => seed.start.indexOf (u i)) ∧ Function.Surjective w ∧
    G.Cert (J A.s 1 r.T r.C) js ∧
    ∀ x y : ℕ, ∃ p, seed.start.Offset (u (unpack n x)) (w (unpack l y)).val.1
      (w (unpack l y)).val.2.1 p ∧ G.flat p = unpack m (applyBits (tags x) y)

theorem anchorOfPrepared (hp : Prepared G g B seed l (Table.tags q0 sl) js) :
    Anchor G seed n l (Table.tags q0 sl) js := by
  obtain ⟨_,u,w,_,_,hl,hw,_,hj,ho⟩ := hp
  exact ⟨u,w,hl,hw,hj,ho⟩

theorem anchorOfBasis {s t : ℕ} {cs : Fin n → Column d e h k} {us : Fin l → Params d e h k}
    (a : BasisTest r (frees cs) (combine us) s t)
    (hf : ∀ q, G.flat (upper k g q) = unpack m q) (hj : G.Cert (J A.s 1 r.T r.C) js)
    (q0 : Fin l → ℕ) (sl : Fin l → List ℕ)
    (ho : ∀ j, seed.start.Offset 0 (us j).1 (us j).2.1 (upper k g (q0 j)))
    (hl : ∀ j, (sl j).length = n)
    (he : ∀ j (i : Fin n) z, Table.entry (cs i) (us j) (G.slot z).1 (G.slot z).2 =
      unpack m (sl j)[i.val]! z) :
    Anchor G seed n l (Table.tags q0 sl) js :=
  ⟨a.lowerAt,Table.restLin a,a.cells _,a.rest_onto,hj,
    Table.realize a seed.start G (fun j => upper k g (q0 j)) sl ho q0 (fun j => hf _) hl he⟩

theorem emptyBank {B : Bank 0} (hd : B.D.Good r) (b : ANF.Spec d e h k)
    (hb : seed.t = b.term r) (h0 : encode b = B.base) :
    B.Good seed (sumSheets (r:=r) (fun i : Fin 0 => Fin.elim0 i)) :=
  B.good _ _ hd b Fin.elim0 hb (by rfl) h0 (fun i => Fin.elim0 i)

set_option maxHeartbeats 1500000 in
theorem identityRow (hp : Anchor G seed n l (Table.tags q0 sl) js)
    (p : Sym r) (c : Eval.Code) (ps : List ℕ) (a : Aff) (ts perm : List ℕ)
    (hp' : Encodes p.val ps) (hid : ∀ i : Fin d, unpack d ps[i.val]! = unit i)
    (hr : c.r = l) (hlen : c.cols.length = n + l)
    (hord : GoodMatrix c.cols.length perm) (hs : Eval.shape c.m c.rows c.cols.length = true)
    (hk : cutTest m c.m js ts = true) (hi : a.test n n = true)
    (he : codeTest c m n q0 sl a [] ts perm = true) : seed.start.Explains p c := by
  have hp1 : p = 1 := Subtype.ext (encodes_eq hp' ⟨hp'.1,hp'.2.1,fun i => (hid i).symm⟩)
  subst p
  subst l
  obtain ⟨u,w,hL,hw,hj,ho⟩ := hp
  obtain ⟨_,ix,_,hix,hin,_,_⟩ := a.cert hi
  have hsur := Finite.surjective_of_injective hin
  obtain ⟨ord,hord'⟩ := ordering perm hlen hord
  have hcut := Fast.project hj hk
  have hk1 : kernelAt r 1 (MulEquiv.refl _) = J A.s 1 r.T r.C := by
    have hz : deltaTop (1 : First d) (MulEquiv.refl (V k)) = 0 := by
      apply LinearMap.ext
      intro x
      simp only [deltaTop,LinearMap.sub_apply,LinearMap.id_apply,top_one,sub_self,LinearMap.zero_apply]
    change J A.s 1 r.T r.C ⊔ LinearMap.range (deltaTop (1 : First d) (MulEquiv.refl (V k))) = _
    rw [hz,LinearMap.range_zero,sup_bot_eq]
  refine seed.start.explains_by_offset (1 : Sym r) (OnTop.one ⟨A,r⟩) c
    (select u ix) w (fun _ => 0) ord ?_ ?_ hw ?_ (by rw [hk1]; exact hcut.dim) ?_
  · intro i j h
    exact (Fast.decode n).symm.injective (hin ((Fast.decode n).injective (hL.1 h)))
  · intro z _
    obtain ⟨x,hx⟩ := hL.2 (seed.start.projectCell z)
    obtain ⟨i,rfl⟩ := (Fast.decode n).surjective x
    obtain ⟨j,rfl⟩ := hsur i
    refine ⟨Fast.decode n j,?_⟩
    rw [select,Equiv.symm_apply_apply]
    exact (seed.start.projectCell_eq z _).mp hx.symm
  · intro i
    exact ⟨0,by rw [one_smul,add_zero]⟩
  · intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := ord.symm.surjective x
    obtain ⟨y,rfl⟩ := (Fast.decode n).surjective i
    obtain ⟨z,rfl⟩ := (Fast.decode c.r).surjective j
    rw [ord.apply_symm_apply]
    dsimp only [select]
    rw [Equiv.symm_apply_apply]
    intro q hq
    obtain ⟨v,hv,hflat⟩ := ho (ix y).val z.val
    have hdif := hq.unique hv
    change Eval.Holds c (ord.symm (unpack n y.val, unpack c.r z.val)) ↔ q - 0 ∈ _
    rw [hk1,sub_zero,hord',read_code c hs]
    have hm : q ∈ J A.s 1 r.T r.C ↔ v ∈ J A.s 1 r.T r.C := by
      conv_lhs => rw [show q = (q-v)+v by abel]
      exact Submodule.add_mem_iff_right _ hdif
    rw [hm,hcut.member v _ hflat,hix]
    simpa only [applyProg,Nat.xor_zero] using code_ok he y z

#print axioms identityRow
#print axioms anchorOfBasis
#print axioms emptyBank
end Gruppen2048.Binary.Fourth.Layer.Symbol
