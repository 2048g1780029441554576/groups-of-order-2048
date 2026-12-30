module

public import Gruppen2048.ChainKernData

/-! # Matrixprodukte über F₂ in gepackten Zahlen

Die Spalten liegen in Bahnen der Breite w; ein Produkt kostet dann nur eine Operation je Spalte des linken Faktors. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary

def lanes (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | v::V => v + 2^w * lanes w V

def mulP (mask : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, P => ((P &&& mask) * c) ^^^ mulP mask cs (P >>> 1)

theorem lanes_bit (w : ℕ) (V : List ℕ) (hV : ∀ v ∈ V, v < 2^w) (j i : ℕ) (hi : i < w) :
    (lanes w V).testBit (w*j+i) = (V.getD j 0).testBit i := by
  induction V generalizing j with
  | nil => simp [lanes]
  | cons v V ih =>
    rw [List.forall_mem_cons] at hV
    rw [lanes,Nat.add_comm v,Nat.testBit_two_pow_mul_add _ hV.1]
    cases j with
    | zero => rw [Nat.mul_zero,Nat.zero_add,ite_eq_left hi]; rfl
    | succ j =>
      rw [ite_eq_right (by rw [Nat.mul_succ]; omega),show w*(j+1)+i-w = w*j+i by rw [Nat.mul_succ]; omega,ih hV.2]; rfl

theorem split_index {w : ℕ} (hw : 0 < w) (n : ℕ) : ∃ j i, i < w ∧ n = w*j+i := ⟨n/w,n%w,Nat.mod_lt _ hw,(Nat.div_add_mod n w).symm⟩

theorem lanes_inj {w : ℕ} {U V : List ℕ} (hU : ∀ v ∈ U, v < 2^w) (hV : ∀ v ∈ V, v < 2^w) (hl : U.length = V.length)
    (h : lanes w U = lanes w V) : U = V := by
  refine List.ext_getElem hl fun j h1 h2 => Nat.eq_of_testBit_eq fun i => ?_
  have e1 : U.getD j 0 = U[j] := by rw [List.getD,List.getElem?_eq_getElem h1]; rfl
  have e2 : V.getD j 0 = V[j] := by rw [List.getD,List.getElem?_eq_getElem h2]; rfl
  by_cases hi : i < w
  · rw [← e1,← e2,← lanes_bit w U hU j i hi,← lanes_bit w V hV j i hi,h]
  · have p : 2^w ≤ 2^i := Nat.pow_le_pow_right (by decide) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hU _ (List.getElem_mem _)) p),Nat.testBit_lt_two_pow (lt_of_lt_of_le (hV _ (List.getElem_mem _)) p)]

theorem lanes_mul (w c : ℕ) (V : List ℕ) : lanes w V * c = lanes w (V.map (· * c)) := by
  induction V with
  | nil => simp [lanes]
  | cons v V ih => rw [lanes,List.map_cons,lanes,← ih]; ring

theorem lanes_xor {w : ℕ} (hw : 0 < w) (V : List ℕ) (f g : ℕ → ℕ) (hf : ∀ v ∈ V, f v < 2^w) (hg : ∀ v ∈ V, g v < 2^w) :
    lanes w (V.map f) ^^^ lanes w (V.map g) = lanes w (V.map fun v => f v ^^^ g v) := by
  refine Nat.eq_of_testBit_eq fun n => ?_
  obtain ⟨j,i,hi,rfl⟩ := split_index hw n
  rw [Nat.testBit_xor,lanes_bit w _ (by simpa using hf) j i hi,lanes_bit w _ (by simpa using hg) j i hi,
    lanes_bit w _ (by simpa using fun v hv => Nat.xor_lt_two_pow (hf v hv) (hg v hv)) j i hi]
  simp only [List.getD,List.getElem?_map]
  cases V[j]? <;> simp

theorem lanes_slice {w : ℕ} (hw : 0 < w) (V : List ℕ) (hV : ∀ v ∈ V, v < 2^w) (s : ℕ) (hs : s < w) :
    lanes w V >>> s &&& lanes w (V.map fun _ => 1) = lanes w (V.map fun v => (v.testBit s).toNat) := by
  have one : (1:ℕ) < 2^w := Nat.one_lt_two_pow (by omega)
  refine Nat.eq_of_testBit_eq fun n => ?_
  obtain ⟨j,i,hi,rfl⟩ := split_index hw n
  rw [Nat.testBit_and,Nat.testBit_shiftRight,lanes_bit w _ (by rintro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact one) j i hi,
    lanes_bit w _ (by simp only [List.mem_map]; rintro _ ⟨v,_,rfl⟩; cases v.testBit s <;> simp <;> omega) j i hi]
  by_cases h0 : i = 0
  · subst h0
    rw [show s+(w*j+0) = w*j+s by omega,lanes_bit w V hV j s hs]
    simp only [List.getD,List.getElem?_map]
    cases V[j]? with
    | none => simp
    | some v => simp only [Option.map_some,Option.getD_some]; cases v.testBit s <;> rfl
  · have z (b : Bool) : b.toNat.testBit i = false := by
      refine Nat.testBit_lt_two_pow (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ i)))
      cases b <;> decide
    simp only [List.getD,List.getElem?_map]
    cases V[j]? with
    | none => simp
    | some v => simp only [Option.map_some,Option.getD_some,z]; rw [show Nat.testBit 1 i = false from z true,Bool.and_false]

theorem mulP_eq {w : ℕ} (hw : 0 < w) (V : List ℕ) (hV : ∀ v ∈ V, v < 2^w) (cs : List ℕ) (hc : ∀ c ∈ cs, c < 2^w) (s : ℕ) (hs : s + cs.length ≤ w) :
    mulP (lanes w (V.map fun _ => 1)) cs (lanes w V >>> s) = lanes w (V.map fun v => applyBits cs (v >>> s)) := by
  induction cs generalizing s with
  | nil =>
    rw [mulP]
    have : ∀ V : List ℕ, lanes w (V.map fun v => applyBits [] (v >>> s)) = 0 := by
      intro V
      induction V with
      | nil => rfl
      | cons v V ih => rw [List.map_cons,lanes,ih]; rfl
    exact (this V).symm
  | cons c cs ih =>
    rw [List.forall_mem_cons] at hc
    rw [List.length_cons] at hs
    have low (n : ℕ) : applyBits cs n < 2^w := by
      have : ∀ cs : List ℕ, (∀ c ∈ cs, c < 2^w) → ∀ n, applyBits cs n < 2^w := by
        intro cs
        induction cs with
        | nil => intro _ n; exact Nat.two_pow_pos _
        | cons c cs ih =>
          intro h n
          rw [List.forall_mem_cons] at h
          rw [applyBits]
          refine Nat.xor_lt_two_pow ?_ (ih h.2 _)
          split
          · exact h.1
          · exact Nat.two_pow_pos _
      exact this cs hc.2 n
    rw [mulP,← Nat.shiftRight_add,ih hc.2 (s+1) (by omega),lanes_slice hw V hV s (by omega),lanes_mul,List.map_map,
      lanes_xor hw V _ _ (fun v _ => by
        change (v.testBit s).toNat * c < _
        cases v.testBit s
        · simp
        · simpa using hc.1) (fun v _ => low _)]
    refine congrArg _ (List.map_congr_left fun v _ => ?_)
    rw [applyBits,Nat.testBit_shiftRight,Nat.add_zero,← Nat.shiftRight_add]
    change (v.testBit s).toNat * c ^^^ _ = _
    cases v.testBit s <;> simp

def bdd (w : ℕ) (V : List ℕ) : Bool := V.all fun v => decide (v < 2^w)

/-- Prüfung U·V = U'·V' für Spaltenlisten. -/
def same (w : ℕ) (U V U' V' : List ℕ) : Bool :=
  decide (0 < w) && bdd w U && bdd w V && bdd w U' && bdd w V' && V.length == V'.length && decide (U.length ≤ w) && decide (U'.length ≤ w) &&
    mulP (lanes w (V.map fun _ => 1)) U (lanes w V) == mulP (lanes w (V'.map fun _ => 1)) U' (lanes w V')

theorem same_sound {w : ℕ} {U V U' V' : List ℕ} (h : same w U V U' V' = true) : V.map (applyBits U) = V'.map (applyBits U') := by
  simp only [same,bdd,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  have e1 := mulP_eq hw V h2 U h1 0 (by omega)
  have e2 := mulP_eq hw V' h4 U' h3 0 (by omega)
  simp only [Nat.shiftRight_zero] at e1 e2
  rw [e1,e2] at h8
  have low (cs : List ℕ) (h : ∀ c ∈ cs, c < 2^w) (n : ℕ) : applyBits cs n < 2^w := by
    induction cs generalizing n with
    | nil => exact Nat.two_pow_pos _
    | cons c cs ih =>
      rw [List.forall_mem_cons] at h
      rw [applyBits]
      refine Nat.xor_lt_two_pow ?_ (ih h.2 _)
      split
      · exact h.1
      · exact Nat.two_pow_pos _
  refine lanes_inj (w := w) ?_ ?_ (by simpa using h5) h8
  · simpa using fun v _ => low U h1 v
  · simpa using fun v _ => low U' h3 v

end Gruppen2048.Chain.Two
