module

public import Gruppen2048.MarkedPlane
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic.Ring

/-!
Untere Schranke für die Anzahl der Typen alternierender Formen mit
ausgezeichneter Linearform. Als Invariante dient die Mächtigkeit des
Durchschnitts von Radikal und Kern der Linearform. In Dimension `d`
nimmt sie jeden der Werte `2 ^ i` mit `i < d` an.
-/

@[expose] public section

namespace Gruppen2048.MarkedLower

open Gruppen2048.Binary

/-! ### Die Invariante -/

/-- Mächtigkeit des Durchschnitts von Radikal und Kern der Linearform. -/
noncomputable def key {d : ℕ} (p : Marked d) : ℕ :=
  Nat.card {x : Vec d // p.l x = 0 ∧ ∀ y, p.b x y = 0}

/-- Äquivalente Paare haben dieselbe Invariante. -/
theorem key_eq {d : ℕ} {p q : Marked d} (h : (markedRel d).r p q) :
    key p = key q := by
  obtain ⟨g, hl, hb⟩ := h
  unfold key
  refine Nat.card_congr (g.toEquiv.subtypeEquiv fun x => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hl x).symm.trans h1, fun y => ?_⟩
    have h3 := h2 (g.symm y)
    rw [hb, g.apply_symm_apply] at h3
    exact h3
  · rintro ⟨h1, h2⟩
    exact ⟨(hl x).trans h1, fun y => (hb x y).trans (h2 (g y))⟩

/-- Die Invariante als Funktion auf den Typen. -/
noncomputable def keyType {d : ℕ} : MarkedTypes d → ℕ :=
  Quotient.lift key (fun p q h => key_eq (p := p) (q := q) h)

/-! ### Rechenregeln für die hyperbolische Ebene -/

theorem one_ne : (1 : F) ≠ 0 := by decide

theorem hyp_add (a b c : F × F) :
    Marked.hyp (a + b) c = Marked.hyp a c + Marked.hyp b c := by
  simp only [Marked.hyp, Prod.fst_add, Prod.snd_add]
  ring

theorem hyp_comm (a b : F × F) : Marked.hyp a b = Marked.hyp b a := by
  simp only [Marked.hyp]
  ring

theorem hyp_self (a : F × F) : Marked.hyp a a = 0 := by
  have h : ∀ x y : F, x * y + y * x = 0 := by
    decide
  exact h a.1 a.2

theorem hyp_zero (c : F × F) : Marked.hyp 0 c = 0 := by
  simp [Marked.hyp]

theorem hyp_zero_right (c : F × F) : Marked.hyp c 0 = 0 := by
  simp [Marked.hyp]

/-- Die hyperbolische Ebene ist nicht ausgeartet. -/
theorem hyp_nondeg (a : F × F) (h : ∀ c, Marked.hyp a c = 0) : a = 0 := by
  refine Prod.ext ?_ ?_
  · have h1 := h (0, 1)
    simpa [Marked.hyp] using h1
  · have h1 := h (1, 0)
    simpa [Marked.hyp] using h1

/-! ### Mächtigkeiten -/

theorem card_vec (n : ℕ) : Nat.card (Vec n) = 2 ^ n := by
  simp

theorem card_true (n : ℕ) : Nat.card (Subtype fun _ : Vec n => True) = 2 ^ n :=
  (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)).trans (card_vec n)

/-- Erzwingt eine Bedingung, dass die erste Komponente verschwindet, so
zählt nur die zweite Komponente. -/
theorem card_zero_prod {U V : Type} [Zero U] (P : U × V → Prop) (Q : V → Prop)
    (h : ∀ u v, P (u, v) ↔ u = 0 ∧ Q v) :
    Nat.card {x // P x} = Nat.card {v // Q v} := by
  refine Nat.card_congr
    ⟨fun x => ⟨x.1.2, ((h x.1.1 x.1.2).mp x.2).2⟩,
      fun v => ⟨(0, v.1), (h 0 v.1).mpr ⟨rfl, v.2⟩⟩, ?_, ?_⟩
  · rintro ⟨⟨u, v⟩, hx⟩
    have hu : u = 0 := ((h u v).mp hx).1
    subst hu
    rfl
  · rintro ⟨v, hv⟩
    rfl

/-! ### Realisierung auf beliebigen Moduln -/

/-- Auf `V` gibt es eine alternierende Form mit nichttrivialer Linearform,
deren Invariante den Wert `2 ^ i` hat. -/
def Realized (V : Type) [AddCommGroup V] [Module F V] (i : ℕ) : Prop :=
  ∃ (l : V →ₗ[F] F) (b : V → V → F),
    (∃ v, l v ≠ 0) ∧
    (∀ x y z, b (x + y) z = b x z + b y z) ∧
    (∀ x y, b x y = b y x) ∧
    (∀ x, b x x = 0) ∧
    Nat.card {x : V // l x = 0 ∧ ∀ y, b x y = 0} = 2 ^ i

/-- Transport entlang eines linearen Isomorphismus. -/
theorem Realized.transport {V W : Type} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {i : ℕ} (e : V ≃ₗ[F] W)
    (h : Realized V i) : Realized W i := by
  obtain ⟨l, b, ⟨v, hv⟩, ha, hs, hz, hc⟩ := h
  refine ⟨l.comp e.symm.toLinearMap, fun x y => b (e.symm x) (e.symm y),
    ⟨e v, ?_⟩, ?_, ?_, ?_, ?_⟩
  · change l (e.symm (e v)) ≠ 0
    rw [e.symm_apply_apply]
    exact hv
  · intro x y z
    change b (e.symm (x + y)) (e.symm z) =
      b (e.symm x) (e.symm z) + b (e.symm y) (e.symm z)
    rw [map_add]
    exact ha _ _ _
  · intro x y
    exact hs _ _
  · intro x
    exact hz _
  · rw [← hc]
    refine Nat.card_congr (e.symm.toEquiv.subtypeEquiv fun x => ?_)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun y => ?_⟩
      have h3 := h2 (e y)
      change b (e.symm x) (e.symm (e y)) = 0 at h3
      rw [e.symm_apply_apply] at h3
      exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun y => h2 (e.symm y)⟩

/-- Transport auf den Standardraum der passenden Dimension. -/
theorem Realized.toVec {V : Type} [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Module.Free F V] {i d : ℕ}
    (hd : Module.finrank F V = d) (h : Realized V i) : Realized (Vec d) i := by
  have he : Module.finrank F V = Module.finrank F (Vec d) :=
    hd.trans (by simp)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  exact h.transport e

/-- Die Nullform mit der ersten Projektion. -/
theorem realized_line (n : ℕ) : Realized (F × Vec n) n := by
  refine ⟨LinearMap.fst F F (Vec n), fun _ _ => 0, ⟨(1, 0), ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact one_ne
  · intro _ _ _
    exact (add_zero (0 : F)).symm
  · intro _ _
    rfl
  · intro _
    rfl
  · refine Eq.trans
      (card_zero_prod (U := F) (V := Vec n) _ (fun _ => True) ?_) (card_true n)
    intro u v
    exact ⟨fun h => ⟨h.1, trivial⟩, fun h => ⟨h.1, fun _ => rfl⟩⟩

/-- Eine hyperbolische Ebene, auf der die Linearform nicht verschwindet,
zusammen mit einem Radikal der Dimension `n`. -/
theorem realized_plane (n : ℕ) : Realized ((F × F) × Vec n) n := by
  refine ⟨(LinearMap.fst F F F).comp (LinearMap.fst F (F × F) (Vec n)),
    fun x y => Marked.hyp x.1 y.1, ⟨((1, 0), 0), ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact one_ne
  · intro x y z
    exact hyp_add x.1 y.1 z.1
  · intro x y
    exact hyp_comm x.1 y.1
  · intro x
    exact hyp_self x.1
  · refine Eq.trans
      (card_zero_prod (U := F × F) (V := Vec n) _ (fun _ => True) ?_) (card_true n)
    intro u v
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨hyp_nondeg u fun c => h2 (c, 0), trivial⟩
    · rintro ⟨rfl, _⟩
      exact ⟨rfl, fun y => hyp_zero y.1⟩

/-- Eine orthogonale hyperbolische Ebene, auf der die Linearform
verschwindet, ändert die Invariante nicht. -/
theorem Realized.extend {V : Type} [AddCommGroup V] [Module F V] {i : ℕ}
    (h : Realized V i) : Realized ((F × F) × V) i := by
  obtain ⟨l, b, ⟨v, hv⟩, ha, hs, hz, hc⟩ := h
  -- Die Form verschwindet, sobald ein Argument null ist.
  have b0 : ∀ x, b 0 x = 0 := fun x => by
    have h := ha 0 0 x
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  have b0' : ∀ x, b x 0 = 0 := fun x => (hs x 0).trans (b0 x)
  refine ⟨l.comp (LinearMap.snd F (F × F) V),
    fun x y => Marked.hyp x.1 y.1 + b x.2 y.2, ⟨(0, v), hv⟩, ?_, ?_, ?_, ?_⟩
  · intro x y z
    change Marked.hyp (x.1 + y.1) z.1 + b (x.2 + y.2) z.2 =
      (Marked.hyp x.1 z.1 + b x.2 z.2) + (Marked.hyp y.1 z.1 + b y.2 z.2)
    rw [hyp_add, ha]
    exact add_add_add_comm _ _ _ _
  · intro x y
    exact congrArg₂ (· + ·) (hyp_comm x.1 y.1) (hs x.2 y.2)
  · intro x
    change Marked.hyp x.1 x.1 + b x.2 x.2 = 0
    rw [hyp_self, hz, add_zero]
  · refine Eq.trans
      (card_zero_prod (U := F × F) (V := V) _
        (fun x => l x = 0 ∧ ∀ y, b x y = 0) ?_) hc
    intro u w
    constructor
    · rintro ⟨h1, h2⟩
      have hu : u = 0 := hyp_nondeg u fun c => by
        have h3 := h2 (c, 0)
        change Marked.hyp u c + b w 0 = 0 at h3
        rw [b0', add_zero] at h3
        exact h3
      refine ⟨hu, h1, fun y => ?_⟩
      have h3 := h2 (0, y)
      change Marked.hyp u (0 : F × F) + b w y = 0 at h3
      rw [hyp_zero_right, zero_add] at h3
      exact h3
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨h1, fun y => ?_⟩
      change Marked.hyp (0 : F × F) y.1 + b w y.2 = 0
      rw [hyp_zero, h2, add_zero]

/-! ### Dimensionen und Induktion -/

theorem finrank_line (n : ℕ) : Module.finrank F (F × Vec n) = n + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  omega

theorem finrank_plane (n : ℕ) :
    Module.finrank F ((F × F) × Vec n) = n + 2 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun]
  omega

/-- In Dimension `d` kommt jeder Exponent `i < d` vor. -/
theorem realized_vec : ∀ d i : ℕ, i < d → Realized (Vec d) i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | 1, i, h => by
      have hi : i = 0 := by omega
      rw [hi]
      exact (realized_line 0).toVec (finrank_line 0)
  | n + 2, i, h => by
      by_cases h1 : i = n + 1
      · rw [h1]
        exact (realized_line (n + 1)).toVec (finrank_line (n + 1))
      · by_cases h2 : i = n
        · rw [h2]
          exact (realized_plane n).toVec (finrank_plane n)
        · have h3 : i < n := by omega
          exact (realized_vec n i h3).extend.toVec (finrank_plane n)

/-- Zu jedem `i < d` gibt es ein Paar mit Invariante `2 ^ i`. -/
theorem exists_key {d i : ℕ} (h : i < d) : ∃ p : Marked d, key p = 2 ^ i := by
  obtain ⟨l, b, ⟨v, hv⟩, ha, hs, hz, hc⟩ := realized_vec d i h
  exact ⟨⟨l, fun h0 => hv (DFunLike.congr_fun h0 v), b, ha, hs, hz⟩, hc⟩

/-! ### Die untere Schranke -/

/-- Es gibt mindestens `d` Typen in Dimension `d`. -/
theorem marked_lower (d : ℕ) : d ≤ Nat.card (MarkedTypes d) := by
  have hex : ∀ i : Fin d, ∃ p : Marked d, key p = 2 ^ (i : ℕ) :=
    fun i => exists_key i.isLt
  choose p hp using hex
  let f : Fin d → MarkedTypes d := fun i => Quotient.mk (markedRel d) (p i)
  have hf : Function.Injective f := by
    intro i j h
    have h1 : key (p i) = key (p j) := congrArg keyType h
    rw [hp i, hp j] at h1
    exact Fin.ext (Nat.pow_right_injective (le_refl 2) h1)
  have h := Nat.card_le_card_of_injective f hf
  have hc : Nat.card (Fin d) = d := by simp
  rw [hc] at h
  exact h

end Gruppen2048.MarkedLower
