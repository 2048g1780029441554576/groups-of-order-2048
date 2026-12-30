module

public import Gruppen2048.ShortSlices
public import Gruppen2048.ShortStream
public import Gruppen2048.ShortCoset

/-! Jeder Erzeuger hat einen eigenen Hebungszeugen. Seine Matrix auf dem
Normalraum kann mit anderen Erzeugern übereinstimmen. Die Wirkung einer
Matrix auf der Geradenliste wird pro Eintrag der Tabelle nur einmal geprüft. -/
@[expose] public section

namespace Gruppen2048.PC.Mark.Slope

set_option Elab.async false
set_option maxHeartbeats 4500000

def checkSlot (u : Plan) (ms : List ℕ) (j : ℕ) : Bool :=
  match ms[j]? with
  | none => true
  | some v =>
    let q := columns u v
    u.restricted j q.1 q.2

def Record.slots (d : Record) (i n : ℕ) : Bool :=
  (List.range n).all fun k => checkSlot d.plan d.actions (i+k)

def liftHint (rs : Code) (u : Plan) (ms : List ℕ) (g : Images) (h : Hint) : Bool :=
  match ms[h.1]? with
  | none => false
  | some v =>
    let q := (columns u v).1
    preCheck rs g (fields rs.length rs.length h.2.1) &&
      directCheck rs g (witnesses rs q h.2.2) q

def liftHints (rs : Code) (u : Plan) (ms : List ℕ) : Moves → List Hint → Bool
  | [], [] => true
  | g :: gs, h :: hs => liftHint rs u ms g h && liftHints rs u ms gs hs
  | _, _ => false

variable {rs : Code} {u : Plan} {gs gs' : Moves} {hs hs' : List Hint}
    {ms : List ℕ} {d : Record} {i : ℕ}

theorem liftHints_append (hl : liftHints rs u ms gs hs = true)
    (hr : liftHints rs u ms gs' hs' = true) :
    liftHints rs u ms (gs ++ gs') (hs ++ hs') = true := by
  induction gs generalizing hs with
  | nil =>
    cases hs with
    | nil => exact hr
    | cons h hs => simp [liftHints] at hl
  | cons g gs ih =>
    cases hs with
    | nil => simp [liftHints] at hl
    | cons h hs =>
      rw [liftHints,Bool.and_eq_true] at hl
      exact Bool.and_eq_true_iff.mpr ⟨hl.1, ih hl.2⟩

theorem liftHints_complete (hc : ∀ j < ms.length, checkSlot u ms j = true)
    (hl : liftHints rs u ms gs hs = true) : thinHints rs u ms gs hs = true := by
  induction gs generalizing hs with
  | nil => cases hs <;> exact hl
  | cons g gs ih =>
    cases hs with
    | nil => exact hl
    | cons h hs =>
      rw [liftHints,Bool.and_eq_true] at hl
      rw [thinHints,Bool.and_eq_true]
      refine ⟨?_,ih hl.2⟩
      have hh := hl.1
      unfold liftHint at hh
      unfold thinHint
      cases he : ms[h.1]? with
      | none => simp [he] at hh
      | some v =>
        have hj := hc h.1 (List.getElem?_eq_some_iff.mp he).choose
        rw [checkSlot,he] at hj
        rw [he] at hh
        simp only [directCheck_eq] at hh
        exact Bool.and_eq_true_iff.mpr ⟨hh,Plan.restricted_sound hj⟩

def Record.portion (a : Record) (r : Code) (s : Moves) (j : ℕ) : Bool :=
  a.slots j 4 &&
  liftHints r a.plan a.actions ((s.drop j).take 4) ((a.hints.drop j).take 4)

def Record.remaining (a : Record) (r : Code) (s : Moves) (j : ℕ) : Bool :=
  a.slots j (a.actions.length-j) &&
  liftHints r a.plan a.actions (s.drop j) (a.hints.drop j)

theorem Record.continueAt (hc : d.portion rs gs i = true)
    (ht : d.remaining rs gs (i+4) = true) : d.remaining rs gs i = true := by
  rw [portion,Bool.and_eq_true] at hc
  rw [remaining,Bool.and_eq_true] at ht ⊢
  constructor
  · have a := hc.1
    have b := ht.1
    simp only [slots,List.all_eq_true,List.mem_range] at a b ⊢
    intro k hk
    by_cases h : k < 4
    · exact a k h
    · have h' := b (k - 4) (by omega)
      rwa [show i+4+(k-4) = i+k by omega] at h'
  · have h := ht.2
    rw [← List.drop_drop, ← List.drop_drop] at h
    have hp := liftHints_append hc.2 h
    rw [List.take_append_drop,List.take_append_drop] at hp
    exact hp

theorem Record.restore (ht : d.remaining rs gs 0 = true) : d.rest rs gs 0 = true := by
  rw [remaining,Bool.and_eq_true] at ht
  apply liftHints_complete _ ht.2
  simpa only [slots,List.all_eq_true,List.mem_range,Nat.zero_add,Nat.sub_zero] using ht.1

end Gruppen2048.PC.Mark.Slope

#print axioms Gruppen2048.PC.Mark.Slope.Record.restore
#print axioms Gruppen2048.PC.Mark.Slope.Record.continueAt
