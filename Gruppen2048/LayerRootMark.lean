module

public import Gruppen2048.LayerRootWire
public import Gruppen2048.CubicSmallTint

/-! Mark an image by the multiset of restrictions of its linear forms. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k : ℕ}

abbrev Ray := ℕ × ℕ × ℕ
abbrev Rays := List Ray

def sample (a : Ops d e h) (p : First d) (q : First e) (j : Ray) :=
  if j.1 = 0 then a.B (p (unpack d j.2.1)) (q (unpack e j.2.2))
  else a.S (q (unpack e j.1))

noncomputable def mark (a : Ops d e h) (p : First d) (q : First e) (l : Rays) :=
  ∑ z : Vec h, 2 ^ pack (fun j => decide (formMap h z (sample a p q j) = 1)) l

def Wire.sampleAt (w : Wire) (ps qs : List ℕ) (j : Ray) :=
  if j.1 = 0 then bil2 w.act (applyBits ps j.2.1) (applyBits qs j.2.2)
  else applyBits w.sq (applyBits qs j.1)

def Wire.tag (w : Wire) (h : ℕ) (ps qs : List ℕ) (l : Rays) : ℕ :=
  let rows := transpose h (l.map (w.sampleAt ps qs))
  ((List.range (2^h)).map fun z => 2 ^ applyBits rows z).sum

theorem dot_pack {α : Type} [Inhabited α] (l : List α) (f : α → ℕ) (h z : ℕ) :
    pack (fun j => decide (formMap h (unpack h z) (unpack h (f j)) = 1)) l =
      applyBits (transpose h (l.map f)) z := by
  apply unpack_inj (pack_bound _ _) (applyBits_lt ?_ z)
  · funext j
    have hl : (transpose h (l.map f)).length = h := by simp [transpose]
    rw [unpack_applyBits hl,Finset.sum_apply]
    have eq (i : Fin h) :
        unpack l.length ((transpose h (l.map f))[i.val]!) j = unpack h (f l[j.val]!) i := by
      have hi : i.val < (List.range h).length := by simp
      rw [transpose,map_bang _ hi,show (List.range h)[i.val]! = i.val by simp,
        row_bit (List.length_map _),map_bang _ j.isLt]
      rfl
    simp only [Pi.smul_apply,eq,smul_eq_mul,← formMap_apply]
    rw [unpack,pack_bit _ j.isLt]
    split <;> rename_i hh
    · exact (of_decide_eq_true hh).symm
    · rcases scalar_cases (formMap h (unpack h z) (unpack h (f l[j.val]!))) with ha | ha
      · exact ha.symm
      · rw [getElem!_pos l j.val j.isLt] at ha
        simp [ha] at hh
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    simpa only [row,List.length_map] using pack_bound (fun c : ℕ => c.testBit i) (l.map f)

theorem tag_eq {a : Ops d e h} {w : Wire} (ha : w.Fits a.S a.B)
    {p : First d} {q : First e} {ps qs : List ℕ}
    (hp : Encodes p ps) (hq : Encodes q qs) (l : Rays) : mark a p q l = w.tag h ps qs l := by
  have he (j) : sample a p q j = unpack h (w.sampleAt ps qs j) := by
    simp only [sample,Wire.sampleAt]
    split <;> simp only [ha.sq.apply,ha.act.apply,hp.apply,hq.apply]
  rw [mark,unpack_sum]
  simp only [he,dot_pack,Wire.tag]

theorem mark_move {a b : Ops d e h} {P : First d} {Q : First e} {Z : First h}
    (m : a.Maps b P.toLinearMap Q.toLinearMap Z.toLinearMap)
    (l : Rays) : mark a 1 1 l = mark b P Q l := by
  let R := ((Small.Tint.dual h).trans Z.symm.dualMap).trans (Small.Tint.dual h).symm
  have hr (z : Vec h) (x : Vec h) : formMap h (R z) (Z x) = formMap h z x := by
    change Small.Tint.dual h ((Small.Tint.dual h).symm (Z.symm.dualMap (Small.Tint.dual h z)))
      (Z x) = Small.Tint.dual h z x
    rw [LinearEquiv.apply_symm_apply]
    change Small.Tint.dual h z (Z.symm (Z x)) = _
    rw [LinearEquiv.symm_apply_apply]
  have he (j) : sample b P Q j = Z (sample a 1 1 j) := by
    unfold sample
    split
    · exact (m.2 _ _).symm
    · exact (m.1 _).symm
  unfold mark
  rw [← R.toEquiv.sum_comp (fun z => 2 ^ pack
    (fun j => decide (formMap h z (sample b P Q j) = 1)) l)]
  refine Finset.sum_congr rfl fun z _ => ?_
  change _ = 2 ^ pack (fun j => decide (formMap h (R z) (sample b P Q j) = 1)) l
  simp only [he,hr]

theorem low_mark {A B : Datum d e h} {P : First d} {Q : First e} {Z : First h}
    (m : A.Admits B (P,Q,Z)) (l : Rays) : mark (low A) 1 1 l = mark (low B) P Q l :=
  mark_move (Z := Z) ⟨m.square_eq,m.action_eq⟩ l

theorem high_mark {A B : Datum d e h} {b : Next A k} {c : Next B k}
    {P : First d} {Q : First e} {Z : First h}
    (hg : A.Admits B (P,Q,Z)) (hl : Link ⟨A,b⟩ ⟨B,c⟩ P) (l : Rays) :
    mark (high ⟨A,b⟩) 1 1 l = mark (high ⟨B,c⟩) P Z l := by
  obtain ⟨Q',Z',U,h',ht,hc⟩ := hl
  obtain rfl : Q' = Q := middle_match_unique _ _ _ _ _ h'.quad_eq hg.quad_eq
  have he : Z' = Z := LinearEquiv.toLinearMap_injective (solve_values_ext A.full
    (fun w => (h'.square_eq w).trans (hg.square_eq w).symm)
    (fun x w => (h'.action_eq x w).trans (hg.action_eq x w).symm))
  subst Z'
  exact mark_move (Z := lin U) ⟨fun w => congrArg Multiplicative.toAdd (ht w),
    fun x w => congrArg Multiplicative.toAdd (hc x w)⟩ l

#print axioms tag_eq
#print axioms low_mark
#print axioms high_mark

end Gruppen2048.Binary.Fourth.Layer.Root
