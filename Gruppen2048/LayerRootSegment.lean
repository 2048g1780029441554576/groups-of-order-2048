module

public import Gruppen2048.LayerRootLift
public import Gruppen2048.LayerRootParents

/-! Composition inside a parent and then across different parents. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k m n : ℕ} {s : Family d e}

structure Segment (s : Family d e) (h k : ℕ) where
  size : ℕ
  height : ℕ
  rows : List Wire
  len : rows.length = height
  a : Fin size → Frame d e h k
  u : Fin height → Datum d e h
  checked : Assembly a u
  fit : ∀ i : Fin height, (rows[i.val]'(i.isLt.trans_eq len.symm)).Fits (u i).S (u i).B
  source : ∀ i, (u i).s = s

def Segment.join (x y : Segment s h k) : Segment s h k where
  size := x.size + y.size
  height := x.height + y.height
  rows := x.rows ++ y.rows
  len := by rw [List.length_append,x.len,y.len]
  a := Fin.append x.a y.a
  u := Fin.append x.u y.u
  checked := x.checked.join y.checked
  fit := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [Fin.append_left,List.getElem_append_left (by simpa [x.len] using j.isLt)]
      exact x.fit j
    | right j =>
      rw [Fin.append_right,List.getElem_append_right (by simp [x.len])]
      simpa [x.len] using y.fit j
  source := by
    intro i
    induction i using Fin.addCases
    · rw [Fin.append_left,x.source]
    · rw [Fin.append_right,y.source]

def Segment.start (s : Family d e) (h k : ℕ) : Segment s h k where
  size := 0
  height := 0
  rows := []
  len := rfl
  a := Fin.elim0
  u := Fin.elim0
  checked := ⟨fun i => i.elim0,fun i => i.elim0,fun _ i => i.elim0⟩
  fit := fun i => i.elim0
  source := fun i => i.elim0

structure Block (a : Fin m → Frame d e h k) (s : Family d e) : Prop where
  over : Orb.Over a s
  sep : Separate a
  eq : ∀ i, (a i).1.s = s

theorem Segment.block (x : Segment s h k) {M : List PQ} {l : Rays}
    (act : Action s M) (hs : Scan h (grass n h) M l x.rows = true)
    (hd : Module.finrank F (solveSpace s) ≤ n) : Block x.a s := by
  rcases x with ⟨m,r,rows,rfl,a,u,ha,hf,ht⟩
  obtain ⟨ho,hsep⟩ := lower_scan u (rows := rows) hf ht act hs hd ha
  refine ⟨ho,hsep,fun i => ?_⟩
  obtain ⟨j,hj⟩ := ha.lower i
  exact (congrArg Datum.s hj).trans (ht j)

variable {L : List Witness.Row} {f : Fin L.length → Family d e}

structure Bundle (f : Fin L.length → Family d e) (a : Fin m → Frame d e h k)
    (seen : List (Fin L.length)) : Prop where
  over : ∀ i ∈ seen, Orb.Over a (f i)
  sep : Separate a
  eq : ∀ i, ∃ j ∈ seen, (a i).1.s = f j

theorem singleton {a : Fin m → Frame d e h k} (f : Fin L.length → Family d e)
    (i : Fin L.length) (b : Block a (f i)) : Bundle f a [i] :=
  ⟨fun j hj => by rw [List.mem_singleton.mp hj]; exact b.over,
   b.sep,fun j => ⟨i,by simp,b.eq j⟩⟩

theorem Bundle.join {a : Fin m → Frame d e h k} {b : Fin n → Frame d e h k}
    {xs ys : List (Fin L.length)} (ha : Bundle f a xs) (hb : Bundle f b ys)
    (hp : Parents L f) (hn : (xs ++ ys).Nodup) : Bundle f (Fin.append a b) (xs ++ ys) := by
  constructor
  · intro j hj U v
    rcases List.mem_append.mp hj with h|h
    · obtain ⟨i,P,hP⟩ := ha.over j h U v
      exact ⟨i.castAdd n,P,by rwa [Fin.append_left]⟩
    · obtain ⟨i,P,hP⟩ := hb.over j h U v
      exact ⟨i.natAdd m,P,by rwa [Fin.append_right]⟩
  · have no (i j P) (hl : Link (a i) (b j) P) : False := by
      obtain ⟨x,hx,h1⟩ := ha.eq i
      obtain ⟨y,hy,h2⟩ := hb.eq j
      obtain ⟨Q,_,_,hg,_,_⟩ := hl
      have he := hp.sep x y P (by
        rw [← h1,← h2]
        exact (middle_match_iff _ _ _).mpr ⟨Q,hg.quad_eq⟩)
      subst y
      exact (List.nodup_append.mp hn).2.2 x hx x hy rfl
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro P hP
    · exact congrArg (Fin.castAdd n) (ha.sep _ _ P hP)
    · exact (no _ _ P hP).elim
    · exact (no _ _ _ hP.symm).elim
    · exact congrArg (Fin.natAdd m) (hb.sep _ _ P hP)
  · intro i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨j,hj,he⟩ := ha.eq i
      exact ⟨j,List.mem_append_left _ hj,by rwa [Fin.append_left]⟩
    | right i =>
      obtain ⟨j,hj,he⟩ := hb.eq i
      exact ⟨j,List.mem_append_right _ hj,by rwa [Fin.append_right]⟩

#print axioms Segment.block
#print axioms Bundle.join

end Gruppen2048.Binary.Fourth.Layer.Root
