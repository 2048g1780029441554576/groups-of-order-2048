module

public import Gruppen2048.LayerBigBook

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d m e h k n : ℕ} {ps : Places} {hp : GoodPlaces d m ps} {us : List Eval.Block}

def Weights (ls : Book) (us : List Eval.Block) :=
  ls.map (List.map Prod.snd) = us.map (fun b => b.entries.map Eval.Entry.weight)

theorem Weights.append {xs ys : Book} {us vs : List Eval.Block}
    (hx : Weights xs us) (hy : Weights ys vs) : Weights (xs ++ ys) (us ++ vs) := by
  unfold Weights at *
  rw [List.map_append,List.map_append,hx,hy]

structure Catalog (d e h k : ℕ) (us : List Eval.Block) (cols : Book) where
  a : Fin us.length → Frame d e h k
  sep : Separate a
  all : Root.All a
  ready : ∀ i, Ready (a i) (us.get i) cols[i.val]!

def catalog {ls : Book} (a : Fin n → Frame d e h k) (hs : Separate a) (hc : Root.All a)
    (hl : Listed a ls) (hw : Weights ls us) : Catalog d e h k us ls := by
  have he : n = us.length := by
    have hh := congrArg List.length hw
    rw [List.length_map,List.length_map,hl.1] at hh
    exact hh
  subst n
  exact ⟨a,hs,hc,hl.ready hw⟩

def Page.catalog (p : Page hp e h k) (hl : FullList hp e h p.keys)
    (hw : Weights p.cols us) : Catalog d e h k us p.cols :=
  Big.catalog _ (p.done hl.toSound).sep ((p.done hl.toSound).all hl) (p.lines hl.toSound) hw

#print axioms Page.catalog


end Gruppen2048.Binary.Fourth.Layer.Big
