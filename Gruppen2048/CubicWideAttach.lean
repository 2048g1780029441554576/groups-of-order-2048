module

public import Gruppen2048.CubicWideRepresent

/-! Connect the active changes and their affine lifts to the compressed
rank calculations on all complementary blocks. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Diagonal

open Pairing

variable {r n : ℕ} {I : Type} {s : Family (r+n) 2} {p : Factors r}
  {ys : I → Two.Row} {rs : List ℕ} {bs : List (List ℕ)}

structure Certificate where
  qs : List ℕ
  zs : List ℕ
  l : ℕ
  u : ℕ

abbrev Certificate.correct (p : Factors r) (y : Two.Row) (c : Certificate) :=
  GoodMatrix r y.top ∧ GoodMatrix 2 c.qs ∧ GoodMatrix 2 c.zs ∧
  (∀ x : Fin 4, applyBits c.zs (applyBits c.qs x) = x.val) ∧ Test p y.top c.qs c.l c.u

noncomputable def active (r : ℕ) (ys : I → Two.Row) (i : I) := decode r (ys i).top

abbrev Distinct (r : ℕ) (ys : I → Two.Row) := ∀ i j : I,
  (∀ k : Fin r, (ys i).top[k.val]! = (ys j).top[k.val]!) → i = j

abbrev Columns (p : Factors r) (n : ℕ) (bs : List (List ℕ)) :=
  ∀ (i : Fin (r+n)) (k : Fin 2), same (p.B (front r n) (unit i) (unit k))
    (unpack 2 (bs[i.val]!)[k.val]!)

theorem sol (h : Represents s (front r n) p) (hB : Columns p n bs) :
    SolutionColumns (model h) [1,2] bs := by
  have hh : ∀ i : Fin 2, same (unit i) (unpack 2 [1,2][i.val]!) := by decide +kernel
  exact ⟨fun i => funext (hh i),fun i k => funext (hB i k)⟩

theorem inverse {qs zs : List ℕ} (hq : GoodMatrix 2 qs) (hz : GoodMatrix 2 zs)
    (hi : ∀ x : Fin 4, applyBits zs (applyBits qs x) = x.val) :
    Encodes (decode 2 qs)⁻¹ zs := by
  have he : (decode 2 qs)⁻¹ = decode 2 zs := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨w,rfl⟩ := (decode 2 qs).surjective x
    obtain ⟨v,hv⟩ := (unpack_bijective 2).surjective w
    change unpack 2 v.val = w at hv
    change (decode 2 qs).symm (decode 2 qs w) = _
    rw [← hv,LinearEquiv.symm_apply_apply,← (decode_encodes hq).apply,
      ← (decode_encodes hz).apply,hi]
  rw [he]
  exact decode_encodes hz

variable (h : Represents s (front r n) p)
  (z : I → Certificate) (hc : ∀ i, (z i).correct p (ys i))

include hc

theorem top (i : I) : Encodes (active r ys i) (ys i).top := decode_encodes (hc i).1

theorem lift (i : I) :
    Lift p (active r ys i) (decode 2 (z i).qs) (get (z i).l) (get (z i).u) :=
  lift_of_test (top z hc i) (decode_encodes (hc i).2.1) (hc i).2.2.2.2

theorem blockData {t : ℕ} {b c d e : Bits r} (h : Represents s (front r n) p)
    (ht : Table p t) (hd : Distinct r ys)
    (hs : ∀ k, Samples t (fun i => (ys i).top) (Three.qcols k) b c d e) :
    BlockData s (Three.coords r n) (active r ys) := by
  refine ⟨?_,fun P => ⟨recognize h ht (top z hc) hs P,?_⟩⟩
  · intro i j he
    apply hd i j
    intro k
    have hu (i : I) : (ys i).top[k.val]! < 2^r := by
      have hh := top z hc i
      have hl := lt_of_lt_of_eq k.isLt hh.1.symm
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hl]
      exact hh.2.1 _ (List.getElem_mem hl)
    apply unpack_inj (hu i) (hu j)
    rw [← (top z hc i).2.2,← (top z hc j).2.2,he]
  · rintro ⟨i,hi⟩
    exact (middle_match_iff _ _ _).mpr ⟨_,((lift z hc i).graded h P hi).quad_eq⟩

include h in
theorem scores (dd : r+n = 7) (D : BlockData s (Three.coords r n) (active r ys))
    (hd : Module.finrank F (solveSpace s) = 2)
    (hg : GoodPlaces (r+n) 28 places7) (hr : SolveRows hg s rs)
    (hB : Columns p n bs)
    (hm : ∀ i, (ys i).tests = [((z i).zs,motions (r+n) 2 2 28 places7 rs [1,2] bs)])
    (i : I) : Two.Model D i (ys i).top (ys i).tests := by
  intro c cs hh b
  let P := D.element i c (lowerOf r n b)
  have hp (x : Vec (r+n)) : front r n (P.val x) = active r ys i (front r n x) :=
    congrArg Prod.fst (block_apply (Three.coords r n) (active r ys i) c (lowerOf r n b) x)
  obtain ⟨_,hq,hz,hi,_⟩ := hc i
  rw [hm,Two.run,List.map_singleton,List.sum_singleton]
  have ht := (lift z hc i).score_eq h P.val hp P rfl hd hg hr (sol h hB)
    (Three.columns_ok (top z hc i) hh b) (inverse hq hz hi)
  have he (ts : List ℕ) : transpose (r+n) ts = transpose 7 ts := by rw [dd]
  rw [systemWords,he] at ht
  rw [Two.trial]
  exact ht

#print axioms blockData
#print axioms scores

end Gruppen2048.Binary.Third.Wide.Diagonal
