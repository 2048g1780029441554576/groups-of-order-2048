module
public import Gruppen2048.ShortNextRank
/-! Zwei Hauptmarken für P₃ als vollem Erweiterungskern. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextRank
open Ext LastPair ThirdSingle Chain
open scoped commutatorElement

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
variable {xs cs : List Q} {μ ν : A →+ ZMod 2}

def encode (f : cocycles φ) (χ : A →+ ZMod 2) (l : List (Ext f)) :=
  bits (l.map fun u => decide (χ u.a ≠ 0))

theorem encode_eq (f : cocycles φ) (l : List (Ext f)) :
    encode f μ l = encode f ν l ↔ ∀ u ∈ l, μ u.a = ν u.a := by
  induction l with
  | nil => simp [encode]
  | cons u l ih =>
    rw [List.forall_mem_cons, ← ih]
    have key : ∀ a b : ZMod 2, decide (a ≠ 0) = decide (b ≠ 0) ↔ a = b := by decide +kernel
    simp only [encode, List.map_cons,bits]
    constructor
    · intro h
      constructor
      · apply (key _ _).mp
        simpa using congrArg (fun n : ℕ => n.testBit 0) h
      · apply Nat.eq_of_testBit_eq
        intro j
        simpa only [Nat.testBit_bit_succ] using congrArg (fun n : ℕ => n.testBit (j+1)) h
    · rintro ⟨h,e⟩
      rw [h,e]

theorem encode_zero (f : cocycles φ) (l : List (Ext f)) : encode f 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [encode,List.map_cons,bits] at ih ⊢
    rw [ih]; rfl

def mark (f : cocycles φ) (xs cs : List Q) (χ : A →+ ZMod 2) :=
  encode f χ (samples f xs cs)

theorem mark_zero (B : Base xs cs) (I : Inv φ μ) (f : cocycles φ) :
    mark f xs cs μ = 0 ↔ series (Ext f) 3 ≤ third f μ := by
  rw [mark,← encode_zero f (samples f xs cs),encode_eq,vanish_iff B I]; rfl

theorem mark_eq (B : Base xs cs) (I : Inv φ μ) (J : Inv φ ν) (f : cocycles φ) :
    mark f xs cs μ = mark f xs cs ν ↔ series (Ext f) 3 ≤ third f (μ-ν) := by
  have K : Inv φ (μ-ν) := by
    intro x a
    simp only [AddMonoidHom.sub_apply,I x a,J x a]
  rw [mark, mark,encode_eq,vanish_iff B K]
  simp only [AddMonoidHom.sub_apply, sub_eq_zero]

/-- Die zwei Funktionale geben die Koordinaten modulo P₄ an. -/
structure Flags (φ : Q →* AddAut A) (μ ν : A →+ ZMod 2) : Prop where
  onto : ∀ x y, ∃ a : A, μ a = x ∧ ν a = y
  first : Inv φ μ
  second : Inv φ ν
  fix : ∀ z, μ z = 0 → ν z = 0 → z + z = 0 ∧ ∀ x, φ x z = z
  gen : ∀ z, μ z = 0 → ν z = 0 → (∃ b, z = b + b) ∨ ∃ x b, z = φ x b - b

def Independent (f : cocycles φ) (xs cs : List Q) (μ ν : A →+ ZMod 2) : Prop :=
  mark f xs cs μ ≠ 0 ∧ mark f xs cs ν ≠ 0 ∧ mark f xs cs μ ≠ mark f xs cs ν

theorem required (B : Base xs cs) (T : Flags φ μ ν) (f : cocycles φ)
    (h : series (Ext f) 3 = (proj f).ker) : Independent f xs cs μ ν := by
  obtain ⟨a,ha,ha'⟩ := T.onto 1 0
  obtain ⟨b,_,hb⟩ := T.onto 0 1
  have ha3 : incHom f (.ofAdd a) ∈ series (Ext f) 3 := by rw [h]; rfl
  have hb3 : incHom f (.ofAdd b) ∈ series (Ext f) 3 := by rw [h]; rfl
  refine ⟨fun h0 => ?_,fun h0 => ?_,fun h0 => ?_⟩
  · have := (inc_third f μ a).mp ((mark_zero B T.first f).mp h0 ha3)
    exact one_ne_zero (ha.symm.trans this)
  · have := (inc_third f ν b).mp ((mark_zero B T.second f).mp h0 hb3)
    exact one_ne_zero (hb.symm.trans this)
  · have := (inc_third f (μ-ν) a).mp ((mark_eq B T.first T.second f).mp h0 ha3)
    rw [AddMonoidHom.sub_apply,ha,ha',sub_zero] at this
    exact one_ne_zero this

theorem passes (B : Base xs cs) (T : Flags φ μ ν) (f : cocycles φ)
    {as : List PC.ShortNextBlock.Axis} {live tags i : ℕ}
    (hc : PC.ShortNextBlock.scan as live tags = true) (hi : i < 128) (hne : i ≠ 0)
    (hs : PC.ShortNextBlock.Span (PC.ShortNextBlock.cols as i)
      (0,mark f xs cs μ,mark f xs cs ν))
    (h : series (Ext f) 3 = (proj f).ker) : live.testBit i = true := by
  obtain ⟨h1,h2,h3⟩ := required B T f h
  exact PC.ShortNextBlock.scan_sound hc hi hne hs h1 h2 h3

#print axioms required
#print axioms passes
end Gruppen2048.Fifth.ShortNextRank
