module
public import Gruppen2048.ShortMarkSetup

/-! Einzelne und vereinigte Wirkungsbahnen als Mengen tatsächlicher Typen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC PC.ShortMark ShortNextForms State Descent Gruppen2048.Fifth.Sym
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {rs : Code} {xs : List Q} {π : Q →* TopV}
  {O U : List ℕ} {a b i : ℕ} {s : Bool}

def area (π : Q →* TopV) (j : ℕ) := region (action π (j.testBit 6) j)
def Bundle (π : Q →* TopV) (O : List ℕ) (n : ℕ) : Prop :=
  ∃ S : Set (OfShape target), S.ncard = n ∧
    (∀ j < 128, ∀ u ∈ area π j, u ∈ S ↔ j ∈ O) ∧
    ∀ u ∈ S, ∃ j < 128, j ∈ O ∧ u ∈ area π j

theorem single (hd : Dom s i) (ho : Orbit π s i O) (hn : (region (action π s i)).ncard = a) :
    Bundle π O a := by
  refine ⟨_,hn,?_,?_⟩
  · intro j hj u hu
    rw [← ho _ j ⟨hj,rfl⟩]
    exact ⟨fun h => intersect h hu,fun h => h.regions.symm ▸ hu⟩
  · intro u hu
    refine ⟨i,hd.1,(ho s i hd).mp ⟨1,1,fun _ _ => rfl⟩,?_⟩
    rwa [area,hd.2]

theorem Bundle.zero (π : Q →* TopV) : Bundle π [] 0 :=
  ⟨∅,by simp,by simp,by simp⟩

theorem Bundle.add (h : Bundle π O a) (k : Bundle π U b) (hd : ∀ j ∈ O, j ∉ U) :
    Bundle π (O++U) (a+b) := by
  obtain ⟨S,hs,es,ds⟩ := h
  obtain ⟨T,ht,et,dt⟩ := k
  have he : Disjoint S T := by
    refine Set.disjoint_left.mpr fun {x} hx hy => ?_
    obtain ⟨j,hj,h,ha⟩ := ds x hx
    exact hd j h ((et j hj x ha).mp hy)
  refine ⟨S ∪ T,by rw [Set.ncard_union_eq he,hs,ht],?_,?_⟩
  · intro j hj u hu
    rw [Set.mem_union,List.mem_append,es j hj u hu,et j hj u hu]
  · intro u hu
    rcases hu with h | h
    · obtain ⟨j,hj,h,ha⟩ := ds _ h
      exact ⟨j,hj,List.mem_append_left _ h,ha⟩
    · obtain ⟨j,hj,h,ha⟩ := dt _ h
      exact ⟨j,hj,List.mem_append_right _ h,ha⟩

def Total (π : Q →* TopV) (rs : Code) (live : ℕ) : Prop :=
  ∀ u : OfShape target, Over 3 rs u.val → ∃ j < 128, live.testBit j = true ∧ u ∈ area π j

theorem Bundle.done (h : Bundle π O a) (hp : PC.Presents rs xs) {live : ℕ} (ht : Total π rs live)
    (hc : ∀ j : Fin 128, live.testBit j.val = true → j.val ∈ O) : number target 3 rs = a := by
  obtain ⟨S,hn,he,hd⟩ := h
  have eq : S = {u : OfShape target | Over 3 rs u.val} := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,_,hj⟩ := hd _ hx
      exact inside ⟨xs,hp⟩ hj
    · intro hx
      obtain ⟨j,hj,hl,ha⟩ := ht _ hx
      exact (he _ hj _ ha).mpr (hc ⟨j,hj⟩ hl)
  rw [eq] at hn
  exact hn

theorem total (D : Ready rs xs π) {live : ℕ} {w : Choice} {d : ShortNextForms.Table} {l : List Cert}
    (hv : valid rs ShortNextForms.switches [6,7] w d = true) (ha : audit d live 128 1 l) :
    Total π rs live := by
  rintro u ⟨a,he,hc⟩
  have hh : profile (isoType a) = [3,3,2,2,1] := he.symm ▸ u.property
  obtain ⟨hf,h3,h4⟩ := profile_tail a hh
  obtain ⟨j⟩ := (show HasCode Q rs from ⟨xs,D.pres⟩).equiv hc
  obtain ⟨A,I,φ,μ,ν,f,M,i,_,hu,hz,⟨E⟩,hF,e⟩ :=
    live_parameter hf h3 h4 j D.pres D.bound D.len D.size D.one D.base hv ha
  refine ⟨i,hu,hz,?_⟩
  rw [area,(standard D.pres D.dirs_eq D.one M E rfl).regions]
  exact ⟨a,f,he,hF,e⟩

#print axioms Bundle.done
#print axioms total
end Gruppen2048.Fifth.ShortMark
