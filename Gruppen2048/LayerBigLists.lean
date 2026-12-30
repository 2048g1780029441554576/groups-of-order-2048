module

public import Gruppen2048.LayerBigBook
public import Gruppen2048.CubicSupportLink

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d n e h : ℕ} {ps : Places} {hp : GoodPlaces d n ps} {L : List Row}

def keys (h : ℕ) (L : List Row) := (L.filter fun x => Nat.ble h x.dim).map brief

theorem full_rows (hp : GoodPlaces d n ps) (hd : d ≤ 6)
    (hl : L.all (checkRow d n e (tables d ps)) = true)
    (hs : L.Pairwise (fun a b => Apart hp (brief a) (brief b)))
    (ha : ∀ s : Family d e, h ≤ Module.finrank F (solveSpace s) →
      ∃ x ∈ L, ∃ P, movedSpace P (rowSpan hp x) = middleSpace s) :
    FullList hp e h (keys h L) := by
  have hw (x) (hx : x ∈ L) := checkRow_sound hp hd (List.all_eq_true.mp hl x hx)
  refine ⟨⟨?_,List.pairwise_map.mpr (hs.filter _)⟩,?_⟩
  · intro l hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    obtain ⟨s,hr,hb,ht,_⟩ := hw x (List.mem_filter.mp hx).1
    exact ⟨s,hr,ht,hb⟩
  · intro s hdim
    obtain ⟨x,hx,P,hP⟩ := ha s hdim
    obtain ⟨t,hr,_,ht,_⟩ := hw x hx
    have he : movedSpace P (middleSpace t) = middleSpace s := by
      rw [rows_middle hp hr]; exact hP
    have hx' : h ≤ x.dim := hdim.trans_eq ((solve_finrank_middle P he).symm.trans ht)
    exact ⟨brief x,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,Nat.ble_eq.mpr hx'⟩,rfl⟩,P,hP⟩

theorem full_mass (hp : GoodPlaces d n ps) (he : e ≤ n) (hd : d ≤ 6)
    (hl : L.all (checkRow d n e (tables d ps)) = true)
    (hs : L.Pairwise (fun a b => Small.Cover.apart d ps a b = true))
    (hm : frames n e / frames e e ≤ (L.map (Small.Cover.mass d)).sum) :
    FullList hp e h (keys h L) := by
  choose s hr _ using fun i : Fin L.length =>
    checkRow_sound hp hd (List.all_eq_true.mp hl _ (L.get_mem i))
  have hv := Root.parents hp he hd L s hr hl hs hm
  have hu (i : Fin L.length) : middleSpace (s i) = rowSpan hp (L.get i) :=
    rows_middle hp (hr i)
  apply full_rows hp hd hl
  · refine List.pairwise_iff_get.mpr ?_
    intro i j hij P heq
    change movedSpace P (rowSpan hp (L.get i)) = rowSpan hp (L.get j) at heq
    rw [← hu,← hu] at heq
    exact (ne_of_lt hij) (hv.sep i j P heq)
  · intro t _
    obtain ⟨i,P,hp'⟩ := hv.all t
    exact ⟨_,L.get_mem i,P,by rw [← hu]; exact hp'⟩

structure Alignment where
  src : Key
  rs : List ℕ
  p : List ℕ
  q : List ℕ

abbrev Alignment.Ok (x : Alignment) (d n e : ℕ) (ps : Places) :=
  GoodRows e n x.rs ∧ GoodMatrix d x.p ∧ GoodMatrix e x.q ∧
  quadOk e (coeffWords ps (transpose d x.p)) x.src.1 x.rs x.q = true

noncomputable def Alignment.target (x : Alignment) (hp : GoodPlaces d n ps)
    (hx : x.Ok d n e ps) := Third.Wide.family hp hx.1

theorem Alignment.rows (x : Alignment) (hp : GoodPlaces d n ps)
    (hx : x.Ok d n e ps) : SolveRows hp (x.target hp hx) x.rs :=
  family_rows hp hx.1

theorem Alignment.aligned (x : Alignment) (hp : GoodPlaces d n ps)
    (hx : x.Ok d n e ps) (hf : Fits hp e x.src) :
    Projects hp x.src (x.target hp hx) ∧
    Module.finrank F (solveSpace (x.target hp hx)) = x.src.2.1 ∧
    Nat.card (Third.Wide.parent (x.target hp hx)) ≤ x.src.2.2 := by
  obtain ⟨s,hr,ht,hb⟩ := hf
  obtain ⟨P,hP⟩ := exists_basis hx.2.1
  obtain ⟨Q,hQ⟩ := exists_basis hx.2.2.1
  have he : movedSpace P (middleSpace s) = middleSpace (x.target hp hx) :=
    (middle_match_iff _ _ _).mpr ⟨Q,quad_ok hp hr (x.rows hp hx) hP hQ hx.2.2.2⟩
  have ho : Nonempty (ParentMaps s (x.target hp hx)) := ⟨⟨P,he⟩⟩
  exact ⟨⟨P,by rw [rows_middle hp hr] at he; exact he⟩,
    (solve_finrank_middle P he).symm.trans ht,(parent_congr ho).symm.le.trans hb⟩

#print axioms Alignment.aligned
#print axioms full_mass

end Gruppen2048.Binary.Fourth.Layer.Big
