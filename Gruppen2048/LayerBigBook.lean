module

public import Gruppen2048.LayerRootSegment
public import Gruppen2048.LayerOrbSmall

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d m e h k n t : ℕ} {ps : Places} {hp : GoodPlaces d m ps}

abbrev Key := List ℕ × ℕ × ℕ

def brief (r : Row) : Key := (r.rs,r.dim,r.stab)

noncomputable def space (hp : GoodPlaces d m ps) (x : Key) :=
  Submodule.span F (vectors (coeffCodec hp) x.1)

def Fits (hp : GoodPlaces d m ps) (e : ℕ) (x : Key) :=
  ∃ s : Family d e, SolveRows hp s x.1 ∧ Module.finrank F (solveSpace s) = x.2.1 ∧
    Nat.card (Third.Wide.parent s) ≤ x.2.2

def Apart (hp : GoodPlaces d m ps) (x y : Key) :=
  ∀ P : First d, movedSpace P (space hp x) ≠ space hp y

structure Sound (hp : GoodPlaces d m ps) (e : ℕ) (L : List Key) : Prop where
  fits : ∀ x ∈ L, Fits hp e x
  sep : L.Pairwise (Apart hp)

structure FullList (hp : GoodPlaces d m ps) (e h : ℕ) (L : List Key) : Prop extends Sound hp e L where
  all : ∀ s : Family d e, h ≤ Module.finrank F (solveSpace s) →
    ∃ x ∈ L, ∃ P, movedSpace P (space hp x) = middleSpace s

variable {L R : List Key}

theorem Sound.split (hl : Sound hp e (L ++ R)) : Sound hp e L ∧ Sound hp e R := by
  obtain ⟨hl',hr',_⟩ := List.pairwise_append.mp hl.sep
  exact ⟨⟨fun x hx => hl.fits x (List.mem_append_left _ hx),hl'⟩,
    ⟨fun x hx => hl.fits x (List.mem_append_right _ hx),hr'⟩⟩

def Projects (hp : GoodPlaces d m ps) (x : Key) (s : Family d e) :=
  ∃ P, movedSpace P (space hp x) = middleSpace s

structure Complete (hp : GoodPlaces d m ps) (L : List Key) (a : Fin n → Frame d e h k) : Prop where
  sep : Separate a
  reach : ∀ x ∈ L, ∃ s : Family d e, Projects hp x s ∧ Orb.Over a s
  parent : ∀ i, ∃ x ∈ L, Projects hp x (a i).1.s

variable {a : Fin n → Frame d e h k} {b : Fin t → Frame d e h k}

theorem Complete.one {x : Key} {s : Family d e} (hc : Block a s) (he : Projects hp x s) :
    Complete hp [x] a :=
  ⟨hc.sep,fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨s,he,hc.over⟩,
    fun i => ⟨x,by simp,by rw [hc.eq]; exact he⟩⟩

theorem Complete.join (ha : Complete hp L a) (hb : Complete hp R b)
    (hs : Sound hp e (L ++ R)) : Complete hp (L ++ R) (Fin.append a b) := by
  constructor
  · have no (i j P) (hl : Link (a i) (b j) P) : False := by
      obtain ⟨x,hx,U,hU⟩ := ha.parent i
      obtain ⟨y,hy,V,hV⟩ := hb.parent j
      obtain ⟨Q,_,_,hg,_,_⟩ := hl
      have hh : movedSpace P (middleSpace (a i).1.s) = middleSpace (b j).1.s :=
        (middle_match_iff (a i).1.s (b j).1.s P).mpr ⟨Q,hg.quad_eq⟩
      apply (List.pairwise_append.mp hs.sep).2.2 _ hx _ hy (V⁻¹*(P*U))
      rw [movedSpace_mul,movedSpace_mul,hU,hh,← hV,← movedSpace_mul,inv_mul_cancel,movedSpace_one]
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro P hP
    · exact congrArg (Fin.castAdd t) (ha.sep _ _ P hP)
    · exact (no _ _ P hP).elim
    · exact (no _ _ _ hP.symm).elim
    · exact congrArg (Fin.natAdd n) (hb.sep _ _ P hP)
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨s,hp',ho⟩ := ha.reach x hx
      refine ⟨s,hp',fun U v => ?_⟩
      obtain ⟨i,P,hP⟩ := ho U v
      exact ⟨i.castAdd t,P,by rwa [Fin.append_left]⟩
    · obtain ⟨s,hp',ho⟩ := hb.reach x hx
      refine ⟨s,hp',fun U v => ?_⟩
      obtain ⟨i,P,hP⟩ := ho U v
      exact ⟨i.natAdd n,P,by rwa [Fin.append_right]⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨x,hx,hx'⟩ := ha.parent i
      exact ⟨x,List.mem_append_left _ hx,by rwa [Fin.append_left]⟩
    | right i =>
      obtain ⟨x,hx,hx'⟩ := hb.parent i
      exact ⟨x,List.mem_append_right _ hx,by rwa [Fin.append_right]⟩

theorem Complete.all (ha : Complete hp L a) (hl : FullList hp e h L) : Root.All a := by
  intro v
  obtain ⟨x,hx,P,hP⟩ := hl.all v.1.s v.1.solve_bound
  obtain ⟨s,⟨U,hU⟩,ho⟩ := ha.reach x hx
  exact ho.transport (P*U⁻¹)
    (by rw [movedSpace_mul,← hU,← movedSpace_mul U⁻¹ U,inv_mul_cancel,movedSpace_one,hP]) v.2

structure Page (hp : GoodPlaces d m ps) (e h k : ℕ) where
  keys : List Key
  size : ℕ
  cols : Book
  frames : Sound hp e keys → Fin size → Frame d e h k
  done : ∀ hs, Complete hp keys (frames hs)
  lines : ∀ hs, Listed (frames hs) cols

def Page.join (x y : Page hp e h k) : Page hp e h k where
  keys := x.keys ++ y.keys
  size := x.size + y.size
  cols := x.cols ++ y.cols
  frames := fun hs => Fin.append (x.frames hs.split.1) (y.frames hs.split.2)
  done := fun hs => (x.done hs.split.1).join (y.done hs.split.2) hs
  lines := fun hs => (x.lines hs.split.1).append (y.lines hs.split.2)

#print axioms Page.join
#print axioms Complete.all

end Gruppen2048.Binary.Fourth.Layer.Big
