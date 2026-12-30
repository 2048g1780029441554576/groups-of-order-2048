module

public import Gruppen2048.LayerRootRowSwitchIdentify
public import Gruppen2048.LayerSwitchCatalog

/-! The numerical orbits are exhaustive and pairwise disjoint as tensor orbits. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch Eval

variable {h : ℕ} {A : Datum 3 4 h} {ws : List ℕ} {gs : List Root.PQ}
  {xs : List Row} {s : Family 3 4}

theorem flip {m n : Switch.Mark s} {P : First 3}
    (hp : Switch.Mark.carries m n P) : Switch.Mark.carries n m P.symm := by
  obtain ⟨Q,hq,he⟩ := hp
  have inv (x : Vec 3) : Q.symm (quad s x) = quad s (P.symm x) := by
    rw [Q.symm_apply_eq,hq,P.apply_symm_apply]
  refine ⟨Q.symm,inv,?_⟩
  rw [← he]
  generalize n.val = t
  have ht : (Tensor.pull P.symm Q.symm inv (Tensor.pull P Q hq t)).t = t.t :=
    (solveMove P Q hq).symm_apply_apply _
  have hc : (Tensor.pull P.symm Q.symm inv (Tensor.pull P Q hq t)).c = t.c := by
    apply LinearMap.ext
    intro x
    change (solveMove P Q hq).symm ((solveMove P Q hq) (t.c (P (P.symm x)))) = t.c x
    rw [P.apply_symm_apply,LinearEquiv.symm_apply_apply]
  exact congrArg₂ (Tensor.mk (s := s)) ht hc

theorem coords {α β : Type} {a : List α} {b : List β} (he : a.length = b.length)
    (j : Fin a.length) : (a.get j,b.get (j.cast he)) ∈ a.zip b := by
  have hj : j.val < (a.zip b).length := by simp [← he,j.isLt]
  simpa [List.getElem_zip] using List.getElem_mem hj

namespace Index

variable (b : Index A ws gs xs)

theorem image (i : Fin xs.length) (j : Fin gs.length) (m : Switch.Mark A.s)
    {z : ℕ} (hm : m.val = interpret A z) (hz : z < 2^(4*h)) :
    Switch.Mark.carries m (b.mark i) (pick 3 (gs.get j).1) ↔
      z = runCols ws ((xs.get i).images.get (j.cast (b.ok _ (xs.get_mem i)).len)) := by
  have v := b.ok _ (xs.get_mem i)
  have hc := v.action _ (coords v.len j)
  exact carries_iff b.positive (b.lift _ (gs.get_mem j)) hz hc.1.2 hc.2 hm rfl

theorem on_row (k i : Fin xs.length) (j : Fin gs.length) :
    Switch.Mark.carries (b.mark k) (b.mark i) (pick 3 (gs.get j).1) ↔
      (xs.get k).ix = (xs.get i).images.get (j.cast (b.ok _ (xs.get_mem i)).len) := by
  have v := b.ok _ (xs.get_mem i)
  have u := b.ok _ (xs.get_mem k)
  have hc := v.action _ (coords v.len j)
  rw [b.image i j (b.mark k) (z := (xs.get k).key) rfl u.lt,u.key]
  exact ⟨index_inj h b.rank u.ix hc.1.1,congrArg (runCols ws)⟩

theorem covers (m : Switch.Mark A.s) (hd : Module.finrank F m.val.core ≤ 3) :
    ∃ i P, Switch.Mark.carries (b.mark i) m P := by
  obtain ⟨k,hn,he,hr⟩ := listed b.dim b.space b.positions m.val m.property
  have hv : live h ws k.val = true := by
    simp only [live,decide_eq_true_eq]
    exact ⟨hn,hr ▸ hd⟩
  obtain ⟨x,hx,hk⟩ := b.all k.val k.isLt hv
  obtain ⟨i,rfl⟩ := List.get_of_mem hx
  obtain ⟨j,hj⟩ := List.get_of_mem hk
  have v := b.ok _ (xs.get_mem i)
  let r := j.cast v.len.symm
  have heq : (xs.get i).images.get (r.cast v.len) = k.val := by simpa [r] using hj
  have hc := v.action _ (coords v.len r)
  have hz : runCols ws k.val < 2^(4*h) := heq ▸ hc.1.2
  exact ⟨i,_,flip ((b.image i r m he hz).mpr (congrArg (runCols ws) heq.symm))⟩

theorem separated
    (hall : ∀ P ∈ Third.Wide.parent A.s, ∃ j : Fin gs.length, pick 3 (gs.get j).1 = P)
    (i k : Fin xs.length) (P : First 3) (hp : Switch.Mark.carries (b.mark i) (b.mark k) P) :
    i = k := by
  have hm : P ∈ Third.Wide.parent A.s := by
    obtain ⟨Q,hq,_⟩ := hp
    exact (middle_match_iff _ _ _).mpr ⟨Q,hq⟩
  obtain ⟨j,rfl⟩ := hall P hm
  have v := b.ok _ (xs.get_mem i)
  have hmem : (xs.get i).ix ∈ (xs.get k).images := by
    rw [(b.on_row i k j).mp hp]
    exact List.get_mem _ _
  rcases lt_trichotomy i k with hl|he|hg
  · exact (List.pairwise_iff_get.mp b.apart i k hl _ v.own hmem).elim
  · exact he
  · exact (List.pairwise_iff_get.mp b.apart k i hg _ hmem v.own).elim

theorem assignment (r : Frame 3 4 3 1) (hr : r.1.s = A.s) :
    ∃ i, ∃ U : Rooms (b.mark i) 3, key ((b.mark i).frame U) = key r := by
  have hh (x : Vec 3) : (1 : First 4) (quad A.s x) = quad r.1.s ((1 : First 3) x) :=
    by rw [hr]; rfl
  obtain ⟨⟨m,U⟩,hl⟩ := Flags.above r hh
  have hd := (Submodule.finrank_mono U.property).trans_eq U.val.property
  obtain ⟨i,P,hp⟩ := b.covers m hd
  obtain ⟨V,hv,_⟩ := Switch.Mark.pullback hp U
  exact ⟨i,V,key_eq.mpr ⟨_,hv.trans hl⟩⟩

theorem catalog {n : ℕ} {a : Fin n → Frame 3 4 3 1} (ha : Root.Block a A.s)
    (hall : ∀ P ∈ Third.Wide.parent A.s, ∃ j : Fin gs.length, pick 3 (gs.get j).1 = P) :
    ∃ f, Catalog a b.mark f := by
  choose f hf using fun i => b.assignment (a i) (ha.eq i)
  exact ⟨f,ha.sep,ha.over,hf,b.separated hall⟩

end Index

#print axioms Index.on_row
#print axioms Index.covers
#print axioms Index.catalog

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
