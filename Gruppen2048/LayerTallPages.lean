module

public import Gruppen2048.LayerTallCost
public import Gruppen2048.LayerRootRowTools
public import Gruppen2048.LayerBigRun

/-! Die Kosten werden in derselben Reihenfolge zusammengefügt wie die Rahmen. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Tall

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Big

variable {d m e h k n t : ℕ} {ps : Places} {hp : GoodPlaces d m ps}

theorem unique (hp : GoodPlaces d m ps) {s u : Family d e} {rs : List ℕ}
    (hs : SolveRows hp s rs) (hu : SolveRows hp u rs) : s = u := by
  apply Subtype.ext
  funext i p
  obtain ⟨j,rfl⟩ := (placesEquiv hp).surjective p
  exact (hs.2 i j).symm.trans (hu.2 i j)

def Priced (p : Page hp e h k) (v : ℕ) :=
  ∀ hs, ∑ i, fee (p.frames hs i) = v

variable {p q : Page hp e h k}

theorem Priced.join (hp' : Priced p n) (hq : Priced q t) :
    Priced (p.join q) (n+t) := by
  intro hs
  change (∑ i : Fin (p.size + q.size), fee (Fin.append
    (p.frames hs.split.1) (q.frames hs.split.2) i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, hp' hs.split.1, hq hs.split.2]

theorem Priced.finish (hpr : Priced p n) (full : FullList hp e h p.keys)
    (hs : d+e+h+k = 11) (hd : 0 < d) (he : 0 < e) (hh : 0 < h) (hk : 0 < k) :
    profileCount [d,e,h,k] = n := by
  have hc := p.done full.toSound
  exact (profile_realized hs hd he hh hk _ hc.sep (fun l => hc.all full (base l))).trans
    (hpr full.toSound)

def Invoice (f : Fin n → Frame d e h k) (xs : List ℕ) :=
  ∀ i, fee (f i) = xs[i.val]!

theorem invoice_cost {xs : List ℕ} {f : Fin n → Frame d e h k}
    (hf : Invoice f xs) (hl : xs.length = n) : ∑ i, fee (f i) = xs.sum := by
  subst n
  unfold Invoice at hf
  simp_rw [hf]
  rw [← List.sum_ofFn]
  congr 1
  exact (congrArg List.ofFn (show (fun i : Fin xs.length => xs[i.val]!) = xs.get from
    funext fun i => getElem!_pos xs i.val i.isLt)).trans (List.ofFn_get xs)

theorem Priced.of_list (p : Page hp e h k) (xs : List ℕ) (hl : xs.length = p.size)
    (hn : xs.sum = n) (hf : ∀ hs, Invoice (p.frames hs) xs) : Priced p n :=
  fun hs => (invoice_cost (hf hs) hl).trans hn

#print axioms Priced.finish
#print axioms Priced.join
#print axioms Priced.of_list
end Gruppen2048.Binary.Fourth.Layer.Tall
