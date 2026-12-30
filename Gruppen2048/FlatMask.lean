module

public import Gruppen2048.FlatStripe

/-! Die Bahnen eines expliziten Systems affiner Erzeuger.
Für die obere Schranke werden die Vertreter rückwärts ausgebreitet.
Für die untere Schranke liefert jedes Bitfeld eine Invariante. -/

@[expose] public section

namespace Gruppen2048.Flat.Mask

def edge (m : ℕ) (gs : List Word) (x y : Fin (2^m)) : Prop :=
  ∃ g ∈ gs, act m g x = y

abbrev Orbits (m : ℕ) (gs : List Word) := Quot (edge m gs)

def spread (m : ℕ) : List Word → ℕ → ℕ
  | [], b => b
  | g::gs, b => spread m gs (b ||| move m g b)

def flood (m : ℕ) (gs : List Word) : ℕ → ℕ → ℕ
  | 0, b => b
  | k+1, b => flood m gs k (spread m gs b)

def ink (cs : List ℕ) (x : ℕ) := cs.map fun c => c.testBit x

def verify (m : ℕ) (gs : List Word) (reps cs : List ℕ) (steps : ℕ) :=
  reps.all (fun r => decide (r < 2^m)) &&
    flood m gs steps (flags id reps) == full m &&
    cs.all (fun c => gs.all (fun g => move m g c == c)) &&
    decide (reps.map (ink cs)).Nodup

variable {m : ℕ} {gs ws : List Word} {b : ℕ} {reps cs : List ℕ} {steps : ℕ}

theorem spread_mem (hw : ws ⊆ gs) (x : Fin (2^m))
    (hx : (spread m ws b).testBit x.val = true) :
    ∃ y : Fin (2^m), b.testBit y.val = true ∧ Quot.mk (edge m gs) x = Quot.mk _ y := by
  induction ws generalizing b with
  | nil => exact ⟨x,hx,rfl⟩
  | cons g ws ih =>
    rw [spread] at hx
    obtain ⟨y,hy,he⟩ := ih (fun _ hm => hw (List.mem_cons_of_mem _ hm)) hx
    rw [Nat.testBit_or,Bool.or_eq_true,move_bit] at hy
    rcases hy with hy|hy
    · exact ⟨y,hy,he⟩
    exact ⟨_,hy,he.trans (Quot.sound ⟨g,hw List.mem_cons_self,rfl⟩)⟩

theorem flood_mem (x : Fin (2^m)) (hx : (flood m gs steps b).testBit x.val = true) :
    ∃ y : Fin (2^m), b.testBit y.val = true ∧ Quot.mk (edge m gs) x = Quot.mk _ y := by
  induction steps generalizing b with
  | zero => exact ⟨x,hx,rfl⟩
  | succ k ih =>
    rw [flood] at hx
    obtain ⟨y,hy,he⟩ := ih hx
    obtain ⟨z,hz,hz'⟩ := spread_mem (gs := gs) (fun _ h => h) y hy
    exact ⟨z,hz,he.trans hz'⟩

theorem count (h : verify m gs reps cs steps = true) :
    Nat.card (Orbits m gs) = reps.length := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr,hf⟩,hc⟩,hd⟩ := h
  let f (i : Fin reps.length) : Fin (2^m) := ⟨reps.get i,hr _ (reps.get_mem i)⟩
  let g (i : Fin reps.length) := Quot.mk (edge m gs) (f i)
  have he (x y : Fin (2^m)) (h : edge m gs x y) : ink cs x.val = ink cs y.val := by
    obtain ⟨a,ha,rfl⟩ := h
    apply List.map_congr_left
    intro b hb
    exact (congrArg (fun c : ℕ => c.testBit x.val) (hc b hb a ha)).symm.trans (move_bit x a b)
  let paint : Orbits m gs → List Bool := Quot.lift (fun x => ink cs x.val) he
  have bij : Function.Bijective g := by
    constructor
    · intro i j hij
      have hh : ink cs (reps.get i) = ink cs (reps.get j) := congrArg paint hij
      have hp := List.pairwise_iff_getElem.mp (List.pairwise_map.mp hd)
      refine Fin.ext ?_
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (hp _ _ _ _ h hh).elim
      · exact h
      · exact (hp _ _ _ _ h hh.symm).elim
    · intro q
      refine Quot.inductionOn q ?_
      intro x
      have hx : (flood m gs steps (flags id reps)).testBit x.val = true := by
        rw [hf,full_bit,decide_eq_true x.isLt]
      obtain ⟨y,hy,he⟩ := flood_mem x hx
      obtain ⟨z,hz,hzy⟩ := (flag_iff _ _ _).mp hy
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
      have hi' : f i = y := Fin.ext (hi.trans hzy)
      exact ⟨i,(congrArg (Quot.mk (edge m gs)) hi').trans he.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective g bij)).symm.trans (Nat.card_fin _)

end Gruppen2048.Flat.Mask
