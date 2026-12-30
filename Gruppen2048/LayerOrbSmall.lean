module

public import Gruppen2048.LayerOrbRows

/-! Kleine Stabilisatoren werden als Ganzes behandelt. Eine einzige
Liste mit Konjugatoren kann zu beliebig vielen Rahmen passen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Support

variable {d e h k m n : ℕ}

abbrev Exact (H : Subgroup (First d)) (ps : List Mat) :=
  ∀ P, P ∈ H ↔ ∃ p ∈ ps, Encodes P p

abbrev GoodPack (d : ℕ) (bs : List Batch) :=
  Top d bs ∧ ∀ b ∈ bs, b.head ∈ members bs

structure Pack (d : ℕ) where
  data : List Batch
  ok : GoodPack d data

def Pack.cols (x : Pack d) := members x.data
def Pack.lines (x : Pack d) : List Line := x.data.map fun b => (b.head,b.items.length)

theorem Pack.valid (x : Pack d) {H : Subgroup (First d)} [Finite H] (hx : Exact H x.cols) :
    ValidRows H x.lines := by
  let := Fintype.ofFinite H
  have ht := x.ok.1
  have hm (p) (hp : p ∈ x.cols) : mat d p ∈ H := (hx _).mpr ⟨p,hp,enc (ht.good _ hp)⟩
  constructor
  · intro l hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact ⟨hm _ (x.ok.2 _ hb),enc (ht.good _ (x.ok.2 _ hb))⟩
  intro f hf
  let g (i : Fin x.cols.length) : H := ⟨mat d (x.cols.get i),hm _ (x.cols.get_mem i)⟩
  have hb : Function.Bijective g := by
    constructor
    · intro i j he
      have hh := enc (ht.good _ (x.cols.get_mem i))
      change Encodes (g i).val _ at hh
      rw [he] at hh
      exact List.nodup_iff_injective_get.mp ht.nd (enc_inj hh (enc (ht.good _ (x.cols.get_mem j))))
    · intro z
      obtain ⟨p,hp,he⟩ := (hx z.val).mp z.property
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨i,Subtype.ext (pick_eq he)⟩
  have he : total H f = (x.cols.map fun u => f (mat d u)).sum := by
    rw [list_sum_fin]
    exact (Equiv.sum_comp (Equiv.ofBijective g hb) (fun u => f u.val)).symm
  rw [he,cols,ht.sum f (fun a b t hu => hf a b _ (hm t hu)),lines,List.map_map]
  rfl

abbrev Book := List (List Line)

def ForFrame (a : Frame d e h k) (ls : List Line) := ValidRows (stab a) ls

def Listed (a : Fin m → Frame d e h k) (ls : Book) :=
  ls.length = m ∧ ∀ i, ForFrame (a i) ls[i.val]!

theorem Listed.append {a : Fin m → Frame d e h k} {b : Fin n → Frame d e h k}
    {xs ys : Book} (hx : Listed a xs) (hy : Listed b ys) :
    Listed (Fin.append a b) (xs ++ ys) := by
  refine ⟨by rw [List.length_append,hx.1,hy.1],?_⟩
  intro i
  induction i using Fin.addCases with
  | left j =>
    rw [Fin.append_left,show (Fin.castAdd n j).val = j.val from rfl,getElem!_pos (xs ++ ys) j.val (by simp [hx.1,hy.1]; omega),
      List.getElem_append_left (j.isLt.trans_eq hx.1.symm),← getElem!_pos xs j.val
        (j.isLt.trans_eq hx.1.symm)]
    exact hx.2 j
  | right j =>
    rw [Fin.append_right]
    have hj : (Fin.natAdd m j).val = m+j.val := rfl
    rw [hj,getElem!_pos (xs ++ ys) (m+j.val) (by simp [hx.1,hy.1]),
      List.getElem_append_right (by rw [hx.1]; omega)]
    have eq := hy.2 j
    rw [getElem!_pos ys j.val (j.isLt.trans_eq hy.1.symm)] at eq
    simpa [hx.1] using eq

theorem Listed.ready {us : List Eval.Block} {a : Fin us.length → Frame d e h k}
    {ls : Book} (hl : Listed a ls)
    (hw : ls.map (List.map Prod.snd) = us.map (fun b => b.entries.map Eval.Entry.weight))
    (i : Fin us.length) : Ready (a i) (us.get i) ls[i.val]! := by
  refine ⟨hl.2 i,?_⟩
  have hi := i.isLt.trans_eq hl.1.symm
  have he := congrArg (fun ws : List (List ℕ) => ws[i.val]?) hw
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem i.isLt,
    Option.map_some,Option.some.injEq] at he
  rw [getElem!_pos ls i.val hi]
  exact he

#print axioms Pack.valid
#print axioms Listed.append
#print axioms Listed.ready

end Gruppen2048.Binary.Fourth.Layer.Orb
