module

public import Gruppen2048.LayerOrbChunks
public import Gruppen2048.LayerEvidence

/-! Eine geprüfte Liste von Spalten und Gewichten kann für alle Rahmen
mit derselben aktiven Gruppe wiederverwendet werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide Third.Support

variable {d e h k r n : ℕ} {ls : List Line}

structure ValidRows (H : Subgroup (First d)) [Finite H] (ls : List Line) : Prop where
  mem : ∀ l ∈ ls, mat d l.1 ∈ H ∧ Encodes (mat d l.1) l.1
  sum : ∀ f, Invariant H f → total H f = (ls.map (value f)).sum

def Pattern (r n : ℕ) (us : List Mat) (ls : List Line) :=
  ∀ (H : Subgroup (First (r+n))) [Finite H], Front (r := r) (n := n) H us → ValidRows H ls

abbrev Match (u : Eval.Block) (ls : List Line) :=
  ls.map Prod.snd = u.entries.map Eval.Entry.weight

variable {a : Frame d e h k} {u : Eval.Block}

theorem Match.length (he : Match u ls) : ls.length = u.entries.length := by
  simpa only [List.length_map] using congrArg List.length he

def atLine (ls : List Line) (j : ℕ) := ls[j]!

theorem Match.at_get (he : Match u ls) (j : Fin u.entries.length) :
    atLine ls j.val = ls.get (j.cast he.length.symm) := by
  have hj : j.val < ls.length := he.length.symm ▸ j.isLt
  rw [atLine,getElem!_pos ls j.val hj]
  rfl

theorem Match.expand (he : Match u ls) : ls = List.ofFn
    (fun j : Fin u.entries.length => ((atLine ls j.val).1,(u.entries.get j).weight)) := by
  apply List.ext_getElem (by rw [List.length_ofFn,he.length])
  intro i hi hj
  have hw := congrArg (fun ws : List ℕ => ws[i]?) he
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hi.trans_eq he.length),Option.map_some,Option.some.injEq] at hw
  rw [List.getElem_ofFn]
  exact Prod.ext (by dsimp only [atLine]; rw [getElem!_pos ls i hi]) hw

def Ready (a : Frame d e h k) (u : Eval.Block) (ls : List Line) :=
  ValidRows (stab a) ls ∧ Match u ls

noncomputable def Ready.rep (w : Ready a u ls) (j : Fin u.entries.length) : stab a :=
  ⟨mat d (atLine ls j.val).1,(w.1.mem _ (by rw [w.2.at_get]; exact List.get_mem ..)).1⟩

theorem Ready.encodes (w : Ready a u ls) (j : Fin u.entries.length) :
    Encodes (w.rep j).val (atLine ls j.val).1 :=
  (w.1.mem _ (by rw [w.2.at_get]; exact List.get_mem ..)).2

theorem Ready.formula (w : Ready a u ls) :
    Formula w.rep (fun j => (u.entries.get j).weight) := by
  intro f hf
  rw [w.1.sum f hf]
  conv_lhs => rw [w.2.expand,List.map_ofFn,List.sum_ofFn]
  rfl

noncomputable def Ready.group (w : Ready a u ls) : Grouping a u :=
  grouping (a := a) (u := u) w.rep w.formula

theorem chunk_mem {H : Subgroup (First (r+n))} {us : List Mat}
    (h : Front (r := r) (n := n) H us) {xs : List Chunk}
    (hv : ∀ x ∈ xs, x.pair.1 ∈ us ∧ x.Valid r n us) (l : Line)
    (hl : l ∈ xs.flatMap (Chunk.lines r n)) :
    mat (r+n) l.1 ∈ H ∧ Encodes (mat (r+n) l.1) l.1 := by
  obtain ⟨x,hx,hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hu,ha,hc,_⟩ := hv x hx
  have he := Three.columns_ok (enc ha) (enc hc) p.1
  dsimp only
  rw [mat,pick_eq he]
  exact ⟨h.mem hu _ _,he⟩

theorem pattern {bs cs : List Batch} {xs : List Chunk} (ha : Top r bs)
    (hc : Bottom n cs) (he : xs.map Chunk.pair = grid bs cs)
    (hv : ∀ x ∈ xs, x.pair.1 ∈ members bs ∧ x.Valid r n (members bs))
    (hl : xs.flatMap (Chunk.lines r n) = ls) :
    Pattern r n (members bs) ls := by
  subst ls
  intro H _ h
  exact ⟨chunk_mem h hv,fun f hf => chunks_sum h ha hc hf he (fun x hx => (hv x hx).2)⟩

#print axioms Ready.group
#print axioms pattern

end Gruppen2048.Binary.Fourth.Layer.Orb
