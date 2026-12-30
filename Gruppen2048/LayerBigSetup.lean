module

public import Gruppen2048.LayerBigFront
public import Gruppen2048.LayerBigLists
public import Gruppen2048.LayerRootBatch

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {r n d e m t : ℕ} {ps : Places} {hp : GoodPlaces (r+n) m ps}

structure Setup (r n e t : ℕ) where
  x : Alignment
  cs : List (List ℕ)
  M : List PQ
  l : Rays
  tests : Fin t → Sample
  masks : Masks e (r+n)

abbrev InputsOk (w : Masks e d) (ts : Fin t → Sample) :=
  w.ws.length = e ∧
  (∀ a i, unpack t (w.xs i) a = unpack d (ts a).2.1 i) ∧
  (∀ a (i : Fin e), unpack t w.ws[i.val]! a = unpack e (ts a).2.2 i) ∧
  (∀ a, unpack t w.one a = if (ts a).1 = 1 then 1 else 0) ∧
  (∀ a, unpack t w.two a = if (ts a).1 = 0 ∨ (ts a).1 = 1 then 0 else 1)

abbrev OutputsOk (w : Masks e d) (ts : Fin t → Sample) (cs : List (List ℕ)) :=
  ∀ a i j, unpack t (w.ds i j) a =
    let v := (ts a).2.1
    let y := unpack e (ts a).2.2
    if (ts a).1 = 0 then y i * y j else if (ts a).1 = 1 then 0 else
      unpack e (bil2 cs v v) i * y j

abbrev Setup.Ok (z : Setup r n e t) (m : ℕ) (ps : Places) :=
  z.x.Ok (r+n) m e ps ∧ shapeOk (r+n) (r+n) z.cs = true ∧
  crossOk (r+n) m ps z.x.rs z.cs = true ∧ upperOk r m ps z.x.rs = true ∧
  z.M.all (good (r+n) e z.cs) = true ∧ z.M.all (shortOk r n) = true ∧
  (z.M.map Prod.fst).Nodup ∧ z.x.src.2.2 ≤ z.M.length * (frames n n * 2^(r*n)) ∧
  InputsOk z.masks z.tests ∧ OutputsOk z.masks z.tests z.cs

variable {z : Setup r n e t}

noncomputable def Setup.fam (z : Setup r n e t) (hp : GoodPlaces (r+n) m ps)
    (hz : z.Ok m ps) := z.x.target hp hz.1

theorem Setup.prepare (z : Setup r n e t) (hp : GoodPlaces (r+n) m ps)
    (hz : z.Ok m ps) (hf : Fits hp e z.x.src) :
    let s := z.fam hp hz
    Projects hp z.x.src s ∧ Module.finrank F (solveSpace s) = z.x.src.2.1 ∧
    Scope r n s z.M ∧ Context s z.cs z.M z.masks z.tests (quad s) := by
  obtain ⟨ha,hb,hc,hu,hg,hs,hn,ho,⟨hl,hx,hw,h1,h2⟩,hd⟩ := hz
  obtain ⟨hp',ht,hcard⟩ := z.x.aligned hp ha hf
  have cr := cross_ok hp (z.x.rows hp ha) hb hc
  have H := scope cr (upper_ok (r := r) (n := n) hp (z.x.rows hp ha) hu)
    z.M hg hs hn (hcard.trans ho)
  refine ⟨hp',ht,H,cr,H.moves,⟨hl,hx,hw,h1,h2,?_⟩,fun _ => rfl⟩
  intro a i j
  rw [hd]
  simp only [cr.apply,crossMap_apply]
  rfl

#print axioms Setup.prepare

end Gruppen2048.Binary.Fourth.Layer.Big
