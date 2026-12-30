module

public import Gruppen2048.LayerMotionBank

/-! Aus den Bewegungen aller unteren Zellen wird der exakte Indexbereich für die Fixpunkte gewonnen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Start

abbrev Bits (n : ℕ) := Fin (2^n)
abbrev Moves (n : ℕ) := Bits n → Bits n × Shift

noncomputable def decode (n : ℕ) : Bits n ≃ Vec n := Equiv.ofBijective _ (unpack_bijective n)

variable {n f : ℕ} {l : Vec n → Lower r} {s : Seed r} {p : Sym r} {U : V k ≃* V k}
    {B : Bank n} {v : Vec n → Sheet r} {Q : First e} {Z : First h} {M : Mat}
    {g : Layout d} {b : Moves n} {ix : Bits f → Bits n}

def indexTest (b : Moves n) (ix : Bits f → Bits n) : Bool := decide (
  (∀ i j, ix i = ix j → i = j) ∧ (∀ i, (b (ix i)).1 = ix i) ∧
  ∀ i, (b i).1 = i → ∃ j, ix j = i)

noncomputable def select (l : Vec n → Lower r) (ix : Bits f → Bits n) (x : Vec f) :=
  l (decode n (ix ((decode f).symm x)))

noncomputable def shiftAt (k : ℕ) (g : Layout d) (b : Moves n) (ix : Bits f → Bits n) (x : Vec f) :=
  upper k g (b (ix ((decode f).symm x))).2.q

theorem fixed_cells (hg : B.Good s v) (hi : ∀ x, Increment r (l x).val (v x))
    (hL : Function.Bijective (fun i => s.start.indexOf (l i)))
    (hf : Fits M p.val Q Z U) (ha : A.Admits A (p.val,Q,Z))
    (hc : ∀ x z, lin U (r.C x z) = r.C (p.val x) (Z z))
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) p.val U)
    (hix : indexTest b ix = true)
    (hb : ∀ x : Bits n, B.checks g M e h x.val (b x).1.val (b x).2 = true) :
    Function.Injective (fun i => s.start.indexOf (select l ix i)) ∧
    (∀ z : Points r, p • z = z → ∃ i, z ∈ s.start.cell (select l ix i)) ∧
    ∀ i, ∃ t, p • s.start.classOf (select l ix i,t) =
      s.start.classOf (select l ix i,t+shiftAt k g b ix i) := by
  obtain ⟨hin,hfi,hco⟩ := of_decide_eq_true hix
  refine ⟨fun i j he => (decode f).symm.injective
    (hin _ _ ((decode n).injective (hL.1 he))),?_,?_⟩
  · intro z hz
    obtain ⟨x,hx⟩ := hL.2 (s.start.projectCell z)
    obtain ⟨i,rfl⟩ := (decode n).surjective x
    obtain ⟨w,hw⟩ := (s.start.projectCell_eq z _).mp hx.symm
    obtain ⟨u,t,he⟩ := Bank.moving (p:=p) hg hf ha hc hi rfl (hb i)
    have hh := s.start.affine p ht he (w-u)
    rw [add_sub_cancel] at hh
    change s.start.classOf (l (unpack n i.val),w) = z at hw
    rw [hw,hz] at hh
    have hc' : (b i).1 = i := (decode n).injective (hL.1
      (Subtype.ext (s.start.cell_eq (hh.symm.trans hw.symm))))
    obtain ⟨j,hj⟩ := hco i hc'
    refine ⟨decode f j,w,?_⟩
    rw [select,Equiv.symm_apply_apply,hj]
    exact hw
  · intro i
    let j := (decode f).symm i
    have hh := hb (ix j)
    rw [hfi j] at hh
    exact Bank.staying (p:=p) hg hf ha hc hi rfl hh

#print axioms fixed_cells

end Gruppen2048.Binary.Fourth.Layer.Fast
