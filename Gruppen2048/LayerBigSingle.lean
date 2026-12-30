module

public import Gruppen2048.LayerBigOrbit

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d m e h k t u : ℕ} {ps : Places} {N R : List PQ} {w : Wire} {l : Rays}

noncomputable def single_page (hp : GoodPlaces d m ps) (z : Setup d 0 e t)
    (ho : LocalOk z m ps) (hi : InputsOk z.masks z.tests)
    (hx : OutputsOk z.masks z.tests z.cs) (hm : z.M.all (good d e z.cs) = true)
    (hn : ascending ((N.map Prod.fst).map Third.Support.key) = true)
    (hc : certifies d e h w z.l z.M N = true)
    (hr : R.all (good d e z.cs) = true)
    (hu : (R.map fun x => w.tag h x.1 x.2 z.l).Nodup)
    (hp' : 0 < R.length) (hb : z.x.src.2.2 ≤ N.length * R.length)
    (hw : w.lower d e h z.cs = true)
    (hb' : h + d*h + e*e ≤ u + boundedRank t (z.masks.columns h w))
    (cap : Cap) (hv : cap.ok d e h k z.cs w = true) (x : Shape d 0)
    (hs : Scan k (grass u k) N l [cap.w] = true)
    (ht : select d 0 h k cap.w l N x.cols = true)
    (ht' : grass z.x.src.2.1 h ≤ (tags h R z.l w).length) :
    Page hp e h k := by
  let s := z.x.target hp ho.1
  have cr : Table2 (crossMap s) z.cs := cross_ok hp (z.x.rows hp ho.1) ho.2.1 ho.2.2.1
  have hv' : z.masks.Valid z.tests (quad s) := by
    refine ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2,?_⟩
    intro a i j
    rw [hx]
    simp only [cr.apply,crossMap_apply]
    rfl
  let X (hf : Fits hp e z.x.src) : Lineup s h k x.lines :=
    let H := z.x.aligned hp ho.1 hf
    let hh := certified_covers (A := w.dat cr hw) cr (w.dat_fits cr hw) hm hc hn hr hu hp'
      (H.2.2.trans hb)
    lineup cr hv' H.2.1.le hw hb' cap hv x hh hs ht hr ht'
  exact ⟨[z.x.src],1,[x.lines],fun v => (X (v.fits _ (by simp))).a,
    fun v => Complete.one (X (v.fits _ (by simp))).done
      (z.x.aligned hp ho.1 (v.fits _ (by simp))).1,fun v => (X (v.fits _ (by simp))).listed⟩

#print axioms single_page


end Gruppen2048.Binary.Fourth.Layer.Big
