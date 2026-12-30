module

public import Gruppen2048.LayerRootRowSwitchInterpret
public import Gruppen2048.LayerSwitchTransport

/-! The lifted syzygy action on the four words is the tensor pullback. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Wide Third.Support Orb Switch Eval

variable {h : ℕ} {A : Datum 3 4 h} {P : First 3} {Q : First 4} {Z : First h}
  {zc : List ℕ} {g : Root.PQ}

theorem shift (p : A.Admits A (P,Q,Z)) (hz : Encodes Z zc) (w : ℕ) :
    solveMove P Q p.quad_eq (inject A (unpack h w)) =
      inject A (unpack h (applyBits (transpose h zc) w)) := by
  change solveMove P Q p.quad_eq (Tensor.row A (solveForm (form h w))) = _
  rw [Tensor.shift p]
  change solveMap A.ok ((form h w).comp Z.toLinearMap) =
    solveMap A.ok (form h (applyBits (transpose h zc) w))
  rw [form_comp hz]

def maps (h : ℕ) (g : Root.PQ) (z y : ℕ) :=
  let sy := transpose h g.2
  Nat.beq (runCols sy (row h z 3)) (row h y 3) &&
    (List.range 3).all fun j =>
      Nat.beq (runCols sy (runCols (acts h z) g.1[j]!)) (row h y j)

theorem mapped (p : A.Admits A (P,Q,Z)) (hp : Encodes P g.1) (hz : Encodes Z g.2)
    {z y : ℕ} (ht : maps h g z y = true) :
    Tensor.pull P Q p.quad_eq (interpret A z) = interpret A y := by
  simp only [maps,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,List.mem_range,run_eq] at ht
  apply ext A
  · change solveMove P Q p.quad_eq (inject A (unpack h (row h z 3))) =
      inject A (unpack h (row h y 3))
    rw [shift p hz,ht.1]
  · intro j
    rw [c_bit]
    change solveMove P Q p.quad_eq (inject A (matrix h 3 (acts h z) (P (unit j)))) = _
    have hm : matrix h 3 (acts h z) (unpack 3 g.1[j.val]!) =
        unpack h (applyBits (acts h z) g.1[j.val]!) :=
      (mul_eq h (acts h z) g.1[j.val]!).trans (by rw [run_eq])
    rw [hp.2.2,hm,shift p hz,ht.2 j.val j.isLt]

theorem carries_iff (hh : 0 < h) (hg : Root.Lift A g) {x z y : ℕ}
    (hx : x < 2^(4*h)) (hy : y < 2^(4*h)) (ht : maps h g z y = true)
    {m n : Switch.Mark A.s} (hm : m.val = interpret A x) (hn : n.val = interpret A z) :
    Switch.Mark.carries m n (pick 3 g.1) ↔ x = y := by
  obtain ⟨Q,p⟩ := hg.admits
  have he := mapped p hg.p hg.z ht
  constructor
  · rintro ⟨Q',hq,ha⟩
    obtain rfl : Q' = Q := middle_match_unique _ _ _ _ _ hq p.quad_eq
    rw [hn,hm] at ha
    exact faithful hh hx hy (ha.symm.trans he)
  · rintro rfl
    exact ⟨Q,p.quad_eq,by rw [hn,hm]; exact he⟩

def actions (h : ℕ) (u : Root.Wire) (ps gs : List Root.PQ) :=
  (gs.map Prod.fst == ps.map Prod.fst) &&
    gs.all (fun g => ps.any (fun x => Root.accepts 3 4 h u x g))

theorem lifted {ps gs : List Root.PQ} {u : Root.Wire}
    (ha : Root.Action A.s ps) (hu : u.Fits A.S A.B) (ht : actions h u ps gs = true) :
    gs.map Prod.fst = ps.map Prod.fst ∧ ∀ g ∈ gs, Root.Lift A g := by
  simp only [actions,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true] at ht
  refine ⟨ht.1,?_⟩
  intro g hg
  obtain ⟨x,hx,hg⟩ := ht.2 g hg
  exact Root.lift_ok hu (ha.valid x hx) hg

#print axioms shift
#print axioms mapped
#print axioms carries_iff
#print axioms lifted

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
