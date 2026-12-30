module

public import Gruppen2048.LayerSwitchWord
public import Gruppen2048.LayerBigSetup

/-! Die kurzen Listen der Elternwechsel genügen zum Prüfen der gesamten
Zerlegung. Die übrigen Wechsel induzieren dieselben Rahmenverknüpfungen. -/
@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Wide Third.Pairing Third.Support Orb Root
variable {d e h : ℕ} {s : Family d e} {I J : Type} {ps : List PQ}

structure Entry (s : Family d e) (h : ℕ) where
  lower : SolvePairs s h
  top : Next (ofPair lower) 1
  word : Word
  ok : word.Fits ⟨ofPair lower,top⟩

namespace Entry

noncomputable def model (x : Entry s h) : Frame d e h 1 := ⟨ofPair x.lower,x.top⟩
noncomputable def label (x : Entry s h) : Mark s := view x.model

noncomputable def read {cs : List (List ℕ)} (hc : Table2 (crossMap s) cs)
    (w : Wire) (u : Cap) (hw : w.lower d e h cs = true)
    (hu : u.ok d e h 1 cs w = true) : Entry s h :=
  let A := w.dat hc hw
  let hb := w.dat_fits hc hw
  ⟨⟨(A.S,A.B),A.ok,A.full⟩,u.next (A := A) hc hb hu,⟨w,u.w⟩,hb,u.fits (A := A) hc hb hu⟩

theorem assigned (x y : Entry s h) {z : PQ} (hz : Change s z)
    (ht : Word.test d e x.word y.word z = true) :
    ∃ V' : Rooms y.label h, key (y.label.frame V') = key x.model := by
  obtain ⟨U,_⟩ := Mark.represents y.model
  apply Mark.assign_back (a := x.model) (P := pick d z.1) _ U
  exact ⟨_,hz.quad_eq,(Word.test_iff x.ok y.ok _ _ hz.p hz.q hz.quad_eq).mp ht⟩

theorem separates (x y : Entry s h) (ha : Root.Action s ps)
    (hn : ∀ z ∈ ps, Word.test d e x.word y.word z = false)
    (P : First d) (hp : x.label.carries y.label P) : False := by
  obtain ⟨U,_⟩ := Mark.represents y.model
  obtain ⟨z,hz,he⟩ := Mark.short U ha hp
  have hc := ha.valid z hz
  have hh := (Word.test_iff x.ok y.ok _ _ hc.p hc.q hc.quad_eq).mpr he
  rw [hn z hz] at hh
  contradiction

theorem partition {a : I → Frame d e h 1} (hs : Orb.Separate a) (ho : Orb.Over a s)
    (ha : Root.Action s ps) (r : I → Entry s h) (hr : ∀ i, a i = (r i).model)
    (idx : I → J) (rep : J → I) (step : I → PQ)
    (hit : ∀ i, step i ∈ ps ∧ Word.test d e (r i).word (r (rep (idx i))).word (step i) = true)
    (sep : ∀ i j, i ≠ j → ∀ z ∈ ps,
      Word.test d e (r (rep i)).word (r (rep j)).word z = false) :
    Catalog a (fun j => (r (rep j)).label) idx := by
  refine ⟨hs,ho,?_,?_⟩
  · intro i
    rw [hr i]
    exact assigned _ _ (ha.valid _ (hit i).1) (hit i).2
  · intro i j P hp
    exact Classical.byContradiction fun hn => separates _ _ ha (sep i j hn) P hp

#print axioms partition
end Entry

open Big

theorem above_key {m n : ℕ} {vs : Places} {hp : GoodPlaces d m vs}
    {x : Big.Key} {xs : List Big.Key} {a : Fin n → Frame d e h 1}
    (hc : Complete hp xs a) (hx : x ∈ xs) (hs : Projects hp x s) : Orb.Over a s := by
  obtain ⟨t,⟨P,hP⟩,ho⟩ := hc.reach x hx
  obtain ⟨Q,hQ⟩ := hs
  intro U
  apply ho.transport (Q * P⁻¹)
  change movedSpace _ _ = middleSpace s
  rw [movedSpace_mul,← hP,← movedSpace_mul P⁻¹ P,inv_mul_cancel,movedSpace_one,hQ]

#print axioms above_key
end Gruppen2048.Binary.Fourth.Layer.Switch
