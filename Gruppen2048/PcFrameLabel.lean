module

public import Gruppen2048.PcFrameOrder
public import Gruppen2048.PcMaskEncode
public import Gruppen2048.PcSingleCert

/-!
# Beschriftung von Rahmen durch Bitmasken

Eine Karte `Chart d bs vs` identifiziert die von null verschiedenen Vektoren
der Dimension `d` mit den zulässigen Masken aus `vs`. Jeder Rahmen liefert
dadurch eine gute Basis der Länge zwei, und jede sortierte Ebenenbasis stammt
von einem Rahmen. Ein Wechsel der Orientierung ändert die Menge der drei
nichtleeren Teilsummen nicht, also auch nicht die beschriebene Gruppe.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Die beiden Masken eines Rahmens. -/
def frameBits {d : ℕ} (bs : List ℕ) (q : Frame d) : List ℕ :=
  [encode bs q.val.1,encode bs q.val.2]

/-- Die Spalten `bs` kodieren die von null verschiedenen Vektoren
bijektiv durch die Masken aus `vs`. -/
structure Chart (d : ℕ) (bs vs : List ℕ) : Prop where
  len : bs.length = d
  inj : Function.Injective (encode (d := d) bs)
  mem : ∀ a : ℕ, a ∈ vs ↔ ∃ x : Vec d, x ≠ 0 ∧ encode bs x = a

/-! ### Elementare Aussagen über Listen -/

/-- Zugehörigkeit zu einer Liste mit drei Einträgen. -/
theorem mem_three_iff {α : Type} {a b c x : α} :
    x ∈ [a,b,c] ↔ x = a ∨ x = b ∨ x = c := by
  simp

/-- Die nichtleeren Teilsummen eines Paares von Masken. -/
theorem mem_combos_pair_tail (a b c : ℕ) :
    c ∈ (combos [a,b]).tail ↔ c = a ∨ c = b ∨ c = a ^^^ b := by
  have e : (combos [a,b]).tail = [b ^^^ 0,a ^^^ 0,a ^^^ (b ^^^ 0)] := rfl
  rw [e]
  simp only [Nat.xor_zero]
  refine mem_three_iff.trans ?_
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-! ### Kürzungsregeln in Charakteristik zwei -/

theorem scalar_cancel_ll : ∀ a b : F, a + (a + b) = b := by decide

theorem scalar_cancel_rr : ∀ a b : F, (a + b) + b = a := by decide

theorem scalar_cancel_lr : ∀ a b : F, b + (a + b) = a := by decide

theorem scalar_cancel_rl : ∀ a b : F, (a + b) + a = b := by decide

theorem scalar_swap : ∀ a b : F, b + a = a + b := by decide

theorem vec_cancel_ll {d : ℕ} (x y : Vec d) : x + (x + y) = y := by
  funext i
  exact scalar_cancel_ll (x i) (y i)

theorem vec_cancel_rr {d : ℕ} (x y : Vec d) : (x + y) + y = x := by
  funext i
  exact scalar_cancel_rr (x i) (y i)

theorem vec_cancel_lr {d : ℕ} (x y : Vec d) : y + (x + y) = x := by
  funext i
  exact scalar_cancel_lr (x i) (y i)

theorem vec_cancel_rl {d : ℕ} (x y : Vec d) : (x + y) + x = y := by
  funext i
  exact scalar_cancel_rl (x i) (y i)

theorem vec_swap {d : ℕ} (x y : Vec d) : y + x = x + y := by
  funext i
  exact scalar_swap (x i) (y i)

/-! ### Umorientierungen erhalten die drei Vektoren der Ebene -/

/-- Fallunterscheidung über die sechs Orientierungen. -/
theorem orient_cases {d : ℕ} (j : Fin 6) (x y z : Vec d) :
    (z = (orient j x y).1 ∨ z = (orient j x y).2 ∨
      z = (orient j x y).1 + (orient j x y).2) →
    (z = x ∨ z = y ∨ z = x + y) := by
  fin_cases j
  · rintro (e | e | e)
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  · rintro (e | e | e)
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr (e.trans (vec_swap x y)))
  · rintro (e | e | e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl (e.trans (vec_cancel_ll x y)))
  · rintro (e | e | e)
    · exact Or.inr (Or.inr e)
    · exact Or.inr (Or.inl e)
    · exact Or.inl (e.trans (vec_cancel_rr x y))
  · rintro (e | e | e)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
    · exact Or.inl (e.trans (vec_cancel_lr x y))
  · rintro (e | e | e)
    · exact Or.inr (Or.inr e)
    · exact Or.inl e
    · exact Or.inr (Or.inl (e.trans (vec_cancel_rl x y)))

/-- Die drei Vektoren der umorientierten Basis liegen in der alten Ebene. -/
theorem orient_mem {d : ℕ} (j : Fin 6) (x y z : Vec d)
    (hz : z ∈ [(orient j x y).1,(orient j x y).2,(orient j x y).1 + (orient j x y).2]) :
    z ∈ [x,y,x + y] :=
  mem_three_iff.mpr (orient_cases j x y z (mem_three_iff.mp hz))

/-- Alle drei Vektoren der Ebene eines Rahmens sind von null verschieden. -/
theorem frame_mem_ne_zero {d : ℕ} (q : Frame d) {x : Vec d}
    (hx : x ∈ [q.val.1,q.val.2,q.val.1 + q.val.2]) : x ≠ 0 := by
  rcases mem_three_iff.mp hx with e | e | e
  · rw [e]
    exact q.property.1
  · rw [e]
    exact q.property.2.1
  · rw [e]
    exact fun h => q.property.2.2 (vec_eq_of_add_eq_zero h)

/-! ### Karten und Rahmen -/

variable {d : ℕ} {bs vs : List ℕ}

/-- Die nichtleeren Teilsummen der Rahmenmasken entsprechen genau den
drei Vektoren der Ebene. -/
theorem tail_iff (h : Chart d bs vs) (q : Frame d) (x : Vec d) :
    encode bs x ∈ (combos (frameBits bs q)).tail ↔
      x ∈ [q.val.1,q.val.2,q.val.1 + q.val.2] := by
  refine (mem_combos_pair_tail _ _ _).trans ?_
  rw [← encode_add h.len]
  exact (or_congr h.inj.eq_iff (or_congr h.inj.eq_iff h.inj.eq_iff)).trans
    mem_three_iff.symm

/-- Jede nichtleere Teilsumme ist die Maske eines Vektors der Ebene. -/
theorem Chart.tail (h : Chart d bs vs) (q : Frame d) {a : ℕ}
    (ha : a ∈ (combos (frameBits bs q)).tail) :
    ∃ x ∈ [q.val.1,q.val.2,q.val.1 + q.val.2], encode bs x = a := by
  rcases (mem_combos_pair_tail _ _ _).mp ha with e | e | e
  · exact ⟨q.val.1,mem_three_iff.mpr (Or.inl rfl),e.symm⟩
  · exact ⟨q.val.2,mem_three_iff.mpr (Or.inr (Or.inl rfl)),e.symm⟩
  · exact ⟨q.val.1 + q.val.2,mem_three_iff.mpr (Or.inr (Or.inr rfl)),
      (encode_add h.len q.val.1 q.val.2).trans e.symm⟩

/-- Jeder Rahmen liefert eine gute Basis der Länge zwei. -/
theorem Chart.good (h : Chart d bs vs) (q : Frame d) :
    GoodBasis 2 vs (frameBits bs q) := by
  refine ⟨rfl,fun a ha => ?_⟩
  obtain ⟨x,hx,e⟩ := h.tail q ha
  exact (h.mem a).mpr ⟨x,frame_mem_ne_zero q hx,e⟩

/-- Jede sortierte Ebenenbasis stammt von einem Rahmen. -/
theorem Chart.covers (h : Chart d bs vs) {ys : List ℕ} (hy : ys ∈ planeBases vs) :
    ∃ q : Frame d, frameBits bs q = ys := by
  obtain ⟨a,ha,c,hc,hac,_,_,hys⟩ := mem_planeBases.mp hy
  obtain ⟨x,hx0,ex⟩ := (h.mem a).mp ha
  obtain ⟨y,hy0,ey⟩ := (h.mem c).mp hc
  have hxy : x ≠ y := fun e =>
    Nat.ne_of_lt hac (ex.symm.trans ((congrArg (encode bs) e).trans ey))
  refine ⟨⟨(x,y),hx0,hy0,hxy⟩,?_⟩
  rw [hys]
  change [encode bs x,encode bs y] = [a,c]
  rw [ex,ey]

/-- Ein Rahmen ist durch seine beiden Masken eindeutig bestimmt. -/
theorem Chart.frameBits_injective (h : Chart d bs vs) :
    Function.Injective (frameBits (d := d) bs) := by
  intro q r e
  have e' : [encode bs q.val.1,encode bs q.val.2] =
      [encode bs r.val.1,encode bs r.val.2] := e
  have h1 := List.cons.inj e'
  have h2 := List.cons.inj h1.2
  exact Subtype.ext (Prod.ext (h.inj h1.1) (h.inj h2.1))

/-- Eine Umorientierung des Rahmens beschreibt dieselbe Gruppe. -/
theorem Chart.reorient (h : Chart d bs vs) {p : List ℕ} {rs : Code} {G : Type} [Group G]
    {q r : Frame d} {j : Fin 6} (ho : r.val = orient j q.val.1 q.val.2)
    (hb : HasBasis p 2 G (rs,frameBits bs q)) : HasBasis p 2 G (rs,frameBits bs r) := by
  refine hb.mono (fun a ha => ?_)
  obtain ⟨x,hx,e⟩ := h.tail r ha
  rw [ho] at hx
  rw [← e]
  exact (tail_iff h q x).mpr (orient_mem j q.val.1 q.val.2 x hx)

end Gruppen2048.PC.Plane
