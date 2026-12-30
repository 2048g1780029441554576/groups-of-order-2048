module

public import Gruppen2048.LayerOrbSheet
public import Gruppen2048.LayerOrbExample
public import Gruppen2048.LayerVerify

/-! Join consecutive blocks while preserving the original row order. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Wide Orb

variable {d e h k m n r s : ℕ}
    {a : Fin n → Frame d e h k} {b : Fin m → Frame d e h k}
    {u : Fin r → Datum d e h} {v : Fin s → Datum d e h}

def Distinct (u : Fin r → Datum d e h) :=
  ∀ i j P, LowerLink (u i) (u j) P → i = j

structure Assembly (a : Fin n → Frame d e h k) (u : Fin r → Datum d e h) : Prop where
  above : ∀ i, Orb.Above a (u i)
  lower : ∀ i, ∃ j, (a i).1 = u j
  separate : Distinct u → Separate a

theorem single {A : Datum d e h} (f : Fin n → Next A k)
    (hc : Orb.Above (Orb.family f) A) (hs : Separate (Orb.family f)) :
    Assembly (Orb.family f) (fun _ : Fin 1 => A) :=
  ⟨fun _ => hc,fun _ => ⟨0,rfl⟩,fun _ => hs⟩

theorem empty (A : Datum d e h) (hd : Module.finrank F (allowed A) < k) :
    Assembly (Fin.elim0 : Fin 0 → Frame d e h k) (fun _ : Fin 1 => A) :=
  ⟨fun _ => Orb.Above.empty hd,fun i => i.elim0,fun _ i => i.elim0⟩

theorem Assembly.join (ha : Assembly a u) (hb : Assembly b v) :
    Assembly (Fin.append a b) (Fin.append u v) := by
  constructor
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      intro z
      obtain ⟨l,P,hp⟩ := ha.above i z
      exact ⟨Fin.castAdd m l,P,by rwa [Fin.append_left]⟩
    · rw [Fin.append_right]
      intro z
      obtain ⟨l,P,hp⟩ := hb.above i z
      exact ⟨Fin.natAdd n l,P,by rwa [Fin.append_right]⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · obtain ⟨l,h⟩ := ha.lower i
      exact ⟨Fin.castAdd s l,by rwa [Fin.append_left,Fin.append_left]⟩
    · obtain ⟨l,h⟩ := hb.lower i
      exact ⟨Fin.natAdd r l,by rwa [Fin.append_right,Fin.append_right]⟩
  · intro hd
    have hu : Distinct u := by
      intro i j P hp
      have he := hd (i.castAdd s) (j.castAdd s) P (by rwa [Fin.append_left,Fin.append_left])
      exact Fin.ext (congrArg (@Fin.val (r+s)) he)
    have hv : Distinct v := by
      intro i j P hp
      have he := hd (i.natAdd r) (j.natAdd r) P (by rwa [Fin.append_right,Fin.append_right])
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    have no (i j P) (hl : Link (a i) (b j) P) : False := by
      obtain ⟨x,hx⟩ := ha.lower i
      obtain ⟨y,hy⟩ := hb.lower j
      obtain ⟨Q,Z,_,hg,_,_⟩ := hl
      have hh := hd (x.castAdd s) (y.natAdd r) P (by
        rw [Fin.append_left,Fin.append_right,← hx,← hy]
        exact ⟨Q,Z,hg⟩)
      have he : x.val = r + y.val := congrArg Fin.val hh
      omega
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro P hp
    · exact congrArg (Fin.castAdd m) (ha.separate hu _ _ P hp)
    · exact (no _ _ P hp).elim
    · exact (no _ _ _ hp.symm).elim
    · exact congrArg (Fin.natAdd n) (hb.separate hv _ _ P hp)

def All (a : Fin n → Frame d e h k) :=
  ∀ x : Frame d e h k, ∃ i P, Link x (a i) P

theorem count (hs : Separate a) (hc : All a) : Nat.card (Bases d e h k) = n := by
  let f (i : Fin n) := key (a i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j he
      obtain ⟨_,hp⟩ := key_eq.mp he
      exact hs i j _ hp
    · intro x
      obtain ⟨b,rfl⟩ := Quotient.exists_rep x
      obtain ⟨i,_,hp⟩ := hc b
      exact ⟨i,key_eq.mpr ⟨_,hp.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_fin]

theorem cover {p : ℕ} (E : Fin p → Submodule F (Coeffs d)) (D : Fin p → Datum d e h)
    (hc : ∀ B : Datum d e h, ∃ i P, movedSpace P (middleSpace B.s) = E i)
    (hs : ∀ i j P, movedSpace P (middleSpace (D i).s) = middleSpace (D j).s → i = j)
    (ho : ∀ i, Over a (D i).s) : All a := by
  intro b
  obtain ⟨i,P,hP⟩ := reindex_middle E D hc hs b.1
  exact (ho i).transport P hP b.2

#print axioms Assembly.join
#print axioms count
#print axioms cover

end Gruppen2048.Binary.Fourth.Layer.Root
