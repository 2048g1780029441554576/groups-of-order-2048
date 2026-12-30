module

public import Gruppen2048.FlatMask

/-! # Bahnen zählen: die Felder kodieren die Nummer des Vertreters -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Flat Gruppen2048.Flat.Mask

/-- Benachbarte Stücke der Breite w verbinden. -/
def pairs (w : ℕ) : List ℕ → List ℕ
  | a::b::l => (a + b <<< w) :: pairs w l
  | l => l

/-- Ein Bitfeld aus 2^d Stücken einer Tafel. -/
def knit : ℕ → ℕ → List ℕ → ℕ
  | 0, _, l => l.headD 0
  | d+1, w, l => knit d (2*w) (pairs w l)

def field (d w : ℕ) (tab idx : List ℕ) : ℕ := knit d w (idx.map fun i => tab.getD i 0)

def dec : List Bool → ℕ
  | [] => 0
  | b::l => Nat.bit b (dec l)

def code (cs : List ℕ) (x : ℕ) : ℕ := dec (ink cs x)

/-- Erst auswerten, dann einsetzen. -/
def strict (c : ℕ) (f : ℕ → Bool) : Bool := match c with
  | 0 => f 0
  | n+1 => f (n+1)

theorem strict_eq (c : ℕ) (f : ℕ → Bool) : strict c f = f c := by cases c <;> rfl

/-- Die Felder tragen an den Stellen reps die Nummern js. -/
def marks (reps : List ℕ) : List ℕ → List ℕ → Bool
  | [], js => js.all (· == 0)
  | c::cs, js => strict c (fun c => reps.map (fun r => c.testBit r) == js.map (fun j => j.testBit 0)) && marks reps cs (js.map (· / 2))

theorem marks_sound (reps cs js : List ℕ) (hl : reps.length = js.length) (h : marks reps cs js = true) : reps.map (code cs) = js := by
  induction cs generalizing js with
  | nil =>
    refine List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_
    have := beq_iff_eq.mp (List.all_eq_true.mp h js[i] (List.getElem_mem h2))
    rw [List.getElem_map,this]; rfl
  | cons c cs ih =>
    rw [marks,strict_eq,Bool.and_eq_true,beq_iff_eq] at h
    have e := ih (js.map (· / 2)) (by rw [List.length_map]; exact hl) h.2
    refine List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_
    have h3 : i < reps.length := by simpa using h1
    have e1 := congrArg (fun l : List Bool => l[i]?) h.1
    have e2 := congrArg (fun l : List ℕ => l[i]?) e
    simp only [List.getElem?_map,List.getElem?_eq_getElem h3,List.getElem?_eq_getElem h2,Option.map_some,Option.some.injEq] at e1 e2
    rw [List.getElem_map]
    change Nat.bit (c.testBit reps[i]) (code cs reps[i]) = _
    rw [e1,e2,← Nat.bit_testBit_zero_shiftRight_one js[i],Nat.shiftRight_one]
    simp

def tally (m : ℕ) (gs : List Word) (reps cs : List ℕ) (steps : ℕ) : Bool :=
  reps.all (fun r => decide (r < 2^m)) &&
    flood m gs steps (flags id reps) == full m &&
    cs.all (fun c => strict c fun c => gs.all (fun g => move m g c == c)) &&
    marks reps cs (List.range reps.length)

theorem tally_count {m : ℕ} {gs : List Word} {reps cs : List ℕ} {steps : ℕ} (h : tally m gs reps cs steps = true) :
    Nat.card (Orbits m gs) = reps.length := by
  refine Mask.count (reps := reps) (cs := cs) (steps := steps) ?_
  simp only [tally,strict_eq,Bool.and_eq_true] at h
  simp only [verify,Bool.and_eq_true]
  refine ⟨h.1,decide_eq_true ?_⟩
  have h2 : (reps.map (code cs)).Nodup := by rw [marks_sound reps cs _ (by simp) h.2]; exact List.nodup_range
  have e : reps.map (code cs) = (reps.map (ink cs)).map dec := by rw [List.map_map]; rfl
  rw [e] at h2
  exact List.Nodup.of_map _ h2

end Gruppen2048.Chain.Two
