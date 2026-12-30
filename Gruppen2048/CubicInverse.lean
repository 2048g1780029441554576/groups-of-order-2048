module

public import Gruppen2048.CubicGraded
public import Mathlib.Tactic.Abel

/-! Umkehrung der graduierten Isomorphismen und der Zeugen.
Ein Zeuge für einen Isomorphismus dreistufiger Erweiterungen liefert
durch Umkehren aller Schichtabbildungen einen Zeugen der Gegenrichtung. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

/-- Zwei Summanden der Ordnung höchstens zwei dürfen in einer Gleichung
die Seiten tauschen. -/
theorem swap_of_twice {A : Type*} [AddCommGroup A] {q w m c : A}
    (hq : q + q = 0) (hc : c + c = 0) (hs : q + w = m + c) :
    c + w = m + q := by
  calc
    c + w = c + w + (q + q) := by rw [hq, add_zero]
    _ = c + (q + w) + q := by abel
    _ = c + (m + c) + q := by rw [hs]
    _ = m + q + (c + c) := by abel
    _ = m + q := by rw [hc, add_zero]

variable {P : Vec d ≃ₗ[F] Vec d} {Q : Vec e ≃ₗ[F] Vec e} {Z : Vec h ≃ₗ[F] Vec h}
    {f : M ≃+ N} {l : Vec d → Vec e}

/-- Die Verträglichkeit der Schichtabbildungen ist umkehrbar. -/
theorem Graded.symm (a : Graded u v s s' P Q Z) :
    Graded v u s' s P.symm Q.symm Z.symm where
  quad_eq := by
    intro x
    apply Q.injective
    rw [Q.apply_symm_apply, a.quad_eq, P.apply_symm_apply]
  square_eq := by
    intro b
    apply Z.injective
    rw [Z.apply_symm_apply, a.square_eq, Q.apply_symm_apply]
  action_eq := by
    intro x b
    apply Z.injective
    rw [Z.apply_symm_apply, a.action_eq, P.apply_symm_apply, Q.apply_symm_apply]

/-- Jeder Zeuge besitzt einen Umkehrzeugen; die Korrektur des Schnitts wird
dabei mit `P.symm` und `Q.symm` transportiert. -/
theorem Witness.symm (a : Witness u v s s' P Q Z f l) :
    Witness v u s' s P.symm Q.symm Z.symm f.symm
      (fun x => Q.symm (l (P.symm x))) where
  toGraded := a.toGraded.symm
  inc_eq := by
    intro z
    apply f.injective
    rw [f.apply_symm_apply, a.inc_eq, Z.apply_symm_apply]
  proj_eq := by
    intro b
    apply Q.injective
    rw [Q.apply_symm_apply, ← a.proj_eq, f.apply_symm_apply]
  zero := by
    rw [map_zero P.symm, a.zero, map_zero Q.symm]
  cross_eq := by
    intro x y
    -- Die Ausgangsgleichung an den Urbildern von `x` und `y`.
    have hc := a.cross_eq (P.symm x) (P.symm y)
    rw [P.apply_symm_apply, P.apply_symm_apply] at hc
    apply Q.injective
    simp only [map_add, LinearEquiv.apply_symm_apply]
    -- In Charakteristik zwei tauschen die beiden Kreuzterme die Seiten.
    exact swap_of_twice (twice _) (twice _) hc
  diag_eq := by
    intro x
    -- Die Ausgangsgleichung am Urbild von `x`.
    have hd := a.diag_eq (P.symm x)
    rw [P.apply_symm_apply] at hd
    -- Der Korrekturterm der untersten Schicht geht unter `Z` in den alten über.
    have hz : Z (L.square (Q.symm (l (P.symm x))) +
        B (P.symm x) (Q.symm (l (P.symm x)))) =
        K.square (l (P.symm x)) + C x (l (P.symm x)) := by
      rw [map_add Z, a.square_eq, a.action_eq, Q.apply_symm_apply,
        P.apply_symm_apply]
    apply f.injective
    -- Der Korrekturterm tritt doppelt auf und verschwindet daher.
    rw [f.apply_symm_apply, map_add f, a.inc_eq, hz, hd, ← add_assoc,
      K.inc_twice, zero_add]

end Gruppen2048.Binary.Third.Layers.Model
