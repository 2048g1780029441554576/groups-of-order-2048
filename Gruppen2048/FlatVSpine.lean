module
public import Gruppen2048.FlatLWord
public import Gruppen2048.FlatLDepth

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {G : Type} [Group G] {i : I} {p : Frame G 6}

/-- Die alte 128er-Tabelle liegt in jedem neuen Kern. -/
structure Spine (p : Frame G 6) (i : I) where
  j : K i →* G
  inj : Function.Injective j
  jw : j w = p.w
  jz : j z = p.z

theorem descend : ∀ i, ∀ k : K i, k ≠ 1 → k ≠ v →
    (⁅k,(w : K i)⁆ ≠ 1 ∧ dep k < dep ⁅k,(w : K i)⁆) ∨ (⁅k,(z : K i)⁆ ≠ 1 ∧ dep k < dep ⁅k,(z : K i)⁆) := by
  decide +kernel

theorem faithful (j : K i →* G) (hv : j v ≠ 1) : Function.Injective j := by
  apply (injective_iff_map_eq_one j).mpr
  intro k
  induction k using WellFounded.induction (measure (fun k : K i => 6 - dep k)).wf with
  | h k ih =>
    intro he
    by_contra hn
    have hl : ∀ a : K i, dep k < dep a → j a = 1 → a = 1 := by
      intro a ha
      have hb : ∀ i, ∀ a : K i, dep a ≤ 6 := by decide +kernel
      exact ih a (show 6 - dep a < 6 - dep k from by have := hb i a; omega)
    rcases descend i k hn (by rintro rfl; exact hv he) with h|h
    · exact h.1 (hl _ h.2 (by rw [map_commutatorElement,he,commutatorElement_one_left]))
    exact h.1 (hl _ h.2 (by rw [map_commutatorElement,he,commutatorElement_one_left]))

theorem last_bit : ∀ i, (w : K i)^4 = v := by decide +kernel

variable [Finite G]

theorem w4 (p : Frame G 6) : p.w^4 ∈ series G 5 ∧ p.w^4 ≠ 1 := by
  constructor
  · simpa only [← pow_mul] using p.s.later (by decide : 2 ≤ 3) _ p.hs
  intro h
  apply p.ns
  apply (p.s.square_iff p.l₂ (by decide : 2 ≤ 3) p.l₃ (p.line 5 (by decide) (by decide)) p.hs).mp
  rw [← pow_mul,show 2*2 = 4 from rfl,h]
  exact one_mem _

theorem spine (p : Frame G 6) : ∃ i, Nonempty (Spine p i) := by
  obtain ⟨a,b,e,f,h⟩ := p.table4
  let E (x : K (code a b e f)) := p.word (digits x)
  have hg (x : K (code a b e f)) (k : Fin 3) : E (x * gen k) = E x * E (gen k) := by
    apply Subtype.ext
    unfold E
    rw [digits_mul]
    exact h.read_prod _ _
  have ho : E 1 = 1 := by
    apply Subtype.ext
    simp [E,Frame.word,digits,show (1 : K (code a b e f)).x = 0 from rfl]
  have hm (x y) : E (x*y) = E x * E y := by
    induction y using ind with
    | h => rw [mul_one,ho,mul_one]
    | step y ih k => rw [← mul_assoc,hg,hg,ih,mul_assoc]
  let j := p.core.subtype.comp (show K (code a b e f) →* p.core from ⟨⟨E,ho⟩,hm⟩)
  have hw : j w = p.w := by
    change (p.word (digits (w : K (code a b e f)))).val = _
    simp [Frame.word,digits,w,elt]
  refine ⟨code a b e f,⟨⟨j,faithful j ?_,hw,?_⟩⟩⟩
  · rw [← last_bit,map_pow,hw]
    exact (w4 p).2
  change (p.word (digits (z : K (code a b e f)))).val = _
  simp [Frame.word,digits,z,elt]

end Gruppen2048.Flat.V
