module

public import Gruppen2048.ChainDuoSum

/-! # Bahntafel aus Einzelprüfungen, mit sofort ausgewerteten Zwischenwerten -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Flat Gruppen2048.Flat.Mask

def run (m : ℕ) : Word → ℕ → (ℕ → Bool) → Bool
  | [], b, k => k b
  | g::gs, b, k => strict (pull m g b) fun b => run m gs b k

theorem run_append (m : ℕ) (v w : Word) (b : ℕ) (k : ℕ → Bool) : run m (v ++ w) b k = run m v b fun b => run m w b k := by
  induction v generalizing b with
  | nil => rfl
  | cons g v ih => simp only [List.cons_append,run,strict_eq,ih]

theorem run_eq (m : ℕ) (w : Word) (b : ℕ) (k : ℕ → Bool) : run m w.reverse b k = k (move m w b) := by
  induction w generalizing k with
  | nil => rfl
  | cons g w ih => rw [List.reverse_cons,run_append,ih,run,strict_eq,run,move]

/-- Ein Feld ist unter allen Schritten fest. -/
def still (m : ℕ) (gs : List Word) (c : ℕ) : Bool := strict c fun c => gs.all fun g => run m g.reverse c fun x => x == c

def spreadS (m : ℕ) : List Word → ℕ → (ℕ → Bool) → Bool
  | [], b, k => k b
  | g::gs, b, k => run m g.reverse b fun x => strict (b ||| x) fun b => spreadS m gs b k

theorem spreadS_eq (m : ℕ) (gs : List Word) (b : ℕ) (k : ℕ → Bool) : spreadS m gs b k = k (spread m gs b) := by
  induction gs generalizing b with
  | nil => rfl
  | cons g gs ih => rw [spreadS,run_eq,strict_eq,ih,spread]

def floodS (m : ℕ) (gs : List Word) : ℕ → ℕ → Bool
  | 0, b => b == Mask.full m
  | n+1, b => spreadS m gs b fun b => floodS m gs n b

theorem floodS_eq (m : ℕ) (gs : List Word) (n b : ℕ) : floodS m gs n b = (flood m gs n b == Mask.full m) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [floodS,spreadS_eq,ih,flood]

theorem stills_cons {m : ℕ} {gs : List Word} {c : ℕ} {cs : List ℕ} (h : still m gs c = true) (t : ∀ x ∈ cs, still m gs x = true) :
    ∀ x ∈ c::cs, still m gs x = true := List.forall_mem_cons.mpr ⟨h,t⟩

/-- Bit b der Nummern steht im Feld c: an den Einsen und an den Nullen je ein Vergleich. -/
def markB (reps js : List ℕ) (b c : ℕ) : Bool := strict c fun c =>
  (strict (flags id (((reps.zip js).filter fun p => p.2.testBit b).map Prod.fst)) fun o => c &&& o == o) &&
    c &&& flags id (((reps.zip js).filter fun p => !p.2.testBit b).map Prod.fst) == 0

def half (b : ℕ) (js : List ℕ) : List ℕ := js.map (· / 2^b)

theorem marks_cons {reps js : List ℕ} {b c : ℕ} {cs : List ℕ} (hl : reps.length = js.length) (h : markB reps js b c = true)
    (t : marks reps cs (half (b+1) js) = true) : marks reps (c::cs) (half b js) = true := by
  simp only [markB,strict_eq,Bool.and_eq_true,beq_iff_eq] at h
  have e : (half b js).map (· / 2) = half (b+1) js := by
    simp only [half,List.map_map]
    exact List.map_congr_left fun x _ => by simp only [Function.comp]; rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
  rw [marks,strict_eq,e,t,Bool.and_true,beq_iff_eq]
  refine List.ext_getElem (by simp [half,hl]) fun i h1 h2 => ?_
  have i1 : i < reps.length := by simpa using h1
  have i2 : i < js.length := hl ▸ i1
  have mem : (reps[i],js[i]) ∈ reps.zip js := List.mem_iff_getElem.mpr ⟨i,by simp [i1,i2],by simp⟩
  simp only [half,List.getElem_map]
  rw [← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_zero]
  cases hb : js[i].testBit b
  · have f : (flags id (((reps.zip js).filter fun p => !p.2.testBit b).map Prod.fst)).testBit reps[i] = true :=
      (flag_iff _ _ _).mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,by simp [hb]⟩,rfl⟩,rfl⟩
    have := congrArg (fun n => n.testBit reps[i]) h.2
    simp only [Nat.testBit_and,f,Bool.and_true,Nat.zero_testBit] at this
    exact this
  · have f : (flags id (((reps.zip js).filter fun p => p.2.testBit b).map Prod.fst)).testBit reps[i] = true :=
      (flag_iff _ _ _).mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,hb⟩,rfl⟩,rfl⟩
    have := congrArg (fun n => n.testBit reps[i]) h.1
    simp only [Nat.testBit_and,f,Bool.and_true] at this
    exact this

theorem tally_of {m : ℕ} {gs : List Word} {reps cs : List ℕ} {steps : ℕ} (h1 : reps.all (fun r => decide (r < 2^m)) = true)
    (h2 : strict (flags id reps) (floodS m gs steps) = true) (h3 : ∀ c ∈ cs, still m gs c = true)
    (h4 : marks reps cs (half 0 (List.range reps.length)) = true) : tally m gs reps cs steps = true := by
  rw [strict_eq,floodS_eq] at h2
  have e : half 0 (List.range reps.length) = List.range reps.length := by simp [half]
  rw [e] at h4
  simp only [tally,Bool.and_eq_true]
  refine ⟨⟨⟨h1,h2⟩,List.all_eq_true.mpr fun c hc => ?_⟩,h4⟩
  have := h3 c hc
  simp only [still,strict_eq,run_eq] at this ⊢
  exact this

end Gruppen2048.Chain.Two
