module

public import Gruppen2048.FlatBridge

/-! Die an jeder Stelle gewählten Wörter sind nur kurze Zeugen.
Jedes Bit, das die Liste teilt, wird unabhängig verifiziert. -/

@[expose] public section

namespace Gruppen2048.Flat

open PC

def predict (i : ℕ) (r : Code) :=
  match r[i]? with
  | none => false
  | some a => a.sq.testBit 0

def testWord (i : ℕ) (r : Code) (x y : ℕ) :=
  if predict i r then survives r x else clashes r x y

def tests (i : ℕ) : List Code → List (ℕ × ℕ) → Bool
  | [], [] => true
  | r :: rs, (x,y) :: ws => testWord i r x y && tests i rs ws
  | _, _ => false

def Tested (i : ℕ) (rs : List Code) := ∀ r ∈ rs, ∃ x y, testWord i r x y = true

variable {i d k h : ℕ} {rs ss : List Code} {t : Code → ℕ → Bool}

theorem tested {ws : List (ℕ × ℕ)} (hc : tests i rs ws = true) : Tested i rs := by
  induction rs generalizing ws with
  | nil => simp [Tested]
  | cons r rs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨x,y⟩ := w
      rw [tests,Bool.and_eq_true] at hc
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact ⟨_,_,hc.1⟩
      exact ih hc.2 _ hs

theorem Tested.append (hr : Tested i rs) (hs : Tested i ss) : Tested i (rs ++ ss) :=
  fun _ h => (List.mem_append.mp h).elim (hr _) (hs _)

theorem Tested.iff {G : Type} [Group G] [Finite G] {r : Code} {xs : List G}
    (hc : Tested i rs) (hr : r ∈ rs) (hs : HasShape G (layers d (k+1) h)) (hh : h ≤ 1)
    (hp : Presents r xs) (hb : Bounded r) : predict i r = true ↔ ¬ Skip G 2 := by
  obtain ⟨x,y,hc⟩ := hc r hr
  constructor
  · intro hl s
    rw [testWord,ite_eq_left hl] at hc
    simp only [survives,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hc
    obtain ⟨hl,he⟩ := Quick.powTwo_spec hp hb 3 x hc.1
    exact hc.2 (hp.eq_zero_of_word_eq_one hl (he.trans (eighth hs hh s _)))
  · intro hn
    by_contra hl
    rw [testWord,ite_eq_right hl] at hc
    exact clashes_skip hp hb x y hc ((tail_iff hs).mpr hn)

theorem Tested.pool (hc : Tested i rs) (hs : Stage (layers d (k+1) h) t rs)
    (ha : rs.Pairwise Apart) (hh : h ≤ 1) :
    Pool d (k+1) h (rs.filter fun r => !predict i r) := by
  refine ⟨?_,?_,ha.filter _⟩
  · intro G _ _ hg _
    obtain ⟨r,hr,xs,hx⟩ := hs.cover _ hg.size
    have he := hc.iff hr hg.size hh hx (hs.ready _ hr).1
    refine ⟨r,List.mem_filter.mpr ⟨hr,?_⟩,xs,hx⟩
    cases hl : predict i r
    · rfl
    · exact (he.mp hl hg.skip).elim
  · rintro G _ _ hg r hr ⟨xs,hx⟩
    obtain ⟨hr,hl⟩ := List.mem_filter.mp hr
    have he := hc.iff hr hg hh hx (hs.ready _ hr).1
    by_contra hn
    simp [he.mpr hn] at hl

theorem cyclic_words {cs : List Code} {test : Code → ℕ → Bool} (hs : Stage (layers d (k+1) h) test cs) (ha : cs.Pairwise Apart)
    (hh : h ≤ 1) (hc : Tested i cs) :
    Nat.card (Chain.FallTypes 0 d k) = (cs.filter (predict i)).length := by
  rw [← Chain.switch_card' (Chain.tw h),← Chain.fall_card]
  let I := {t : Types (2^(d+k+h+3)) // Chain.IsFall d k h t}
  let R (t : I) (r : Code) := ∃ a : Law (2^(d+k+h+3)), isoType a = t.val ∧ HasCode (Carrier a) r
  apply count_codes _ R
  · rintro ⟨_,a,rfl,t,s⟩
    have hg := chain_layers t s
    obtain ⟨r,hr,xs,hp⟩ := hs.cover _ hg
    have hl := (hc.iff hr hg hh hp (hs.ready _ hr).1).mpr
      ((tail_iff hg).mp t)
    exact ⟨_,List.mem_filter.mpr ⟨hr,hl⟩,a,rfl,xs,hp⟩
  · intro r hr
    obtain ⟨hr,hl⟩ := List.mem_filter.mp hr
    obtain ⟨G,_,hg,xs,hp⟩ := hs.sound _ hr
    have := hp.finite
    obtain ⟨a,⟨i⟩⟩ := represented G (chain_shape hg).card
    have ha := hg.iso i.symm
    obtain ⟨ys,hy⟩ := HasCode.iso ⟨_,hp⟩ i.symm
    have ht := (tail_iff ha).mpr ((hc.iff hr ha hh hy (hs.ready _ hr).1).mp hl)
    exact ⟨⟨_,a,rfl,ht,chain_shape ha⟩,a,rfl,ys,hy⟩
  · rintro i j _ ⟨a,ha,hr⟩ ⟨b,hb,hs⟩
    exact Subtype.ext (ha.symm.trans (((isoType_eq_iff _ _).mpr (HasCode.equiv hr hs)).trans hb))
  · exact ha.filter _
  · rintro i r s ⟨a,ha,hr⟩ ⟨b,hb,hs⟩ hap
    obtain ⟨j⟩ := (isoType_eq_iff _ _).mp (ha.trans hb.symm)
    exact hap (HasCode.iso hr j) hs

end Gruppen2048.Flat
