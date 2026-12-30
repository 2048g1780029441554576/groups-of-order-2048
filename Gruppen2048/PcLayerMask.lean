module

public import Gruppen2048.PcBinaryCharacter
public import Gruppen2048.PcResidual
public import Gruppen2048.PcFibreIso
public import Gruppen2048.PcTerminal

/-!
# Masken der eindimensionalen Quotienten einer zentralen Schicht

Die Relationen über einer festen Liste von Urbildern liefern Elemente des
Kerns. Nach Wahl von Koordinaten im Kern lesen wir diese Werte als binäre
Matrix. Im Quotienten nach einer Hyperebene werden die Zeilen mit einer
nichtleeren Auswahl von Koordinaten addiert.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {ι : Type} {D : ι → Type} [∀ i, Group (D i)]

def maskSum (b : ι → ℕ) : List ι → ℕ
  | [] => 0
  | i :: is => b i ^^^ maskSum b is

@[simp] theorem testBit_maskSum (b : ι → ℕ) (t : List ι) (j : ℕ) :
    (maskSum b t).testBit j = bitSum (fun i => (b i).testBit j) t := by
  induction t with
  | nil => simp [maskSum, bitSum]
  | cons i t ih => rw [maskSum, Nat.testBit_xor, ih, bitSum]

variable {G H : Type} [Group G] [Group H] {φ : G →* H}
  {rs : Code} {xs : List H} {ws : List G}

def readsMasks (φ : G →* H) (e : φ.ker ≃* (∀ i, D i)) (z : ∀ i, D i)
    (rs : Code) (ws : List G) (b : ι → ℕ) : Prop :=
  relValues rs ws = (List.range (liftSize rs)).map (fun j =>
    (e.symm (fun i => if (b i).testBit j then z i else 1)).val)

/-- Zwei Elemente im Kern der induzierten Projektion. -/
theorem proj_ker_card [Finite G] [Finite H] (hφ : Function.Surjective φ)
    {N : Subgroup G} [N.Normal] (hle : N ≤ φ.ker) (hc : Nat.card N * 2 = Nat.card φ.ker) :
    Nat.card (QuotientGroup.lift N φ hle).ker = 2 := by
  exact Fibre.familyProj_ker_card (k := 1) (N := fun _ => N) hφ
    (fun _ => hle) (fun _ => hc) 0

theorem projection_pair (φ : G →* H) (hc : Nat.card φ.ker = 2) :
    ∃ u : G, u ≠ 1 ∧ u ∈ Subgroup.center G ∧ (∀ x, φ x = 1 ↔ x = 1 ∨ x = u) := by
  obtain ⟨u,hn,h⟩ := (Nat.card_eq_two_iff' (1 : φ.ker)).mp hc
  refine ⟨u, fun he => hn (Subtype.ext he), le_center_of_natCard_eq_two hc u.property, ?_⟩
  intro x
  constructor
  · intro hx
    by_cases h1 : x = 1
    · exact Or.inl h1
    · exact Or.inr (congrArg Subtype.val
        (h ⟨x,hx⟩ (fun he => h1 (congrArg Subtype.val he))))
  · rintro (rfl | rfl)
    · exact map_one φ
    · exact u.property

/-- Aus der Matrix der Relationswerte folgt eine Präsentation im Quotienten. -/
theorem presents_of_pads (hp : Presents rs xs) (hb : Bounded rs)
    (hm : ws.map φ = xs) {u : G} (hu : u ≠ 1) (hc : u ∈ Subgroup.center G)
    (hk : ∀ x, φ x = 1 ↔ x = 1 ∨ x = u) {b : ℕ}
    (hv : relValues rs ws = pads u b (liftSize rs)) :
    Presents (liftCode rs b) (ws ++ [u]) := by
  subst xs
  have hw := hp.rels.length
  rw [List.length_map] at hw
  exact ⟨(relValues_iff hb hw (sq_of_ker_pair φ hu hk) hc).mpr hv,
    Extension.lift_bijective φ u hk hu hp (liftCode_ok rs b)⟩

theorem readsMasks.line [Finite G] [Finite H] (hp : Presents rs xs) (hb : Bounded rs)
    (hφ : Function.Surjective φ) (hm : ws.map φ = xs)
    {e : φ.ker ≃* (∀ i, D i)} {z : ∀ i, D i} {b : ι → ℕ}
    (hr : readsMasks φ e z rs ws b) (hall : ∀ i, ∀ x : D i, x = 1 ∨ x = z i)
    (l : List ι) (hn : l.Nodup) (hl : ∀ i, i ∈ l)
    {N : Subgroup G} [N.Normal] (hle : N ≤ φ.ker) (hc : Nat.card N * 2 = Nat.card φ.ker) :
    ∃ t : List ι, t.Sublist l ∧ t ≠ [] ∧ ∃ u : G ⧸ N,
      Presents (liftCode rs (maskSum b t)) (ws.map (QuotientGroup.mk' N) ++ [u]) := by
  let q := QuotientGroup.mk' N
  let ψ := QuotientGroup.lift N φ hle
  obtain ⟨u,hu,huC,hker⟩ := projection_pair ψ (proj_ker_card hφ hle hc)
  let f := (q.comp φ.ker.subtype).comp e.symm.toMonoidHom
  have hf : ∀ x, f x = 1 ∨ f x = u :=
    fun x => (hker _).mp (show φ (e.symm x).val = 1 from (e.symm x).property)
  have hne : ∃ x, f x ≠ 1 := by
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective N u
    have hxk : x ∈ φ.ker := by
      change ψ (q x) = 1
      rw [show q x = u from hx]
      exact (hker _).mpr (Or.inr rfl)
    refine ⟨e ⟨x,hxk⟩, ?_⟩
    change q (e.symm (e ⟨x,hxk⟩)).val ≠ 1
    rw [e.symm_apply_apply]
    exact hx.symm ▸ hu
  obtain ⟨t,ht,ht',hpar⟩ := binary_character z hall f u (sq_of_ker_pair ψ hu hker) hf hne l hn hl
  refine ⟨t,ht,ht',u,presents_of_pads (φ := ψ) hp hb ?_ hu huC hker ?_⟩
  · rw [List.map_map]
    exact hm
  · rw [← relValues_map, show relValues rs ws = _ from hr, List.map_map]
    unfold pads
    apply List.map_congr_left
    intro j _
    rw [testBit_maskSum]
    exact hpar (fun i => (b i).testBit j)

end Gruppen2048.PC
