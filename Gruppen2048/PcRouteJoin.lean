module

public import Gruppen2048.PcTreeRoute
public import Mathlib.Data.List.Forall2

/-!
# Zusammenfügen geprüfter Wegabschnitte

Lange Listen von Wegen werden abschnittsweise geprüft. Ein `RouteSection`
hält für einen Abschnitt fest, dass die Prüfung gelingt und welche Basen
er der Reihe nach behandelt. Die Abschnitte werden anschließend durch
Anwendung fertiger Sätze verbunden, ohne die Prüfung erneut auszuwerten.

Bei sehr vielen Abschnitten sollte `RouteSection.append` balanciert
geschachtelt werden, etwa über `RouteSection.append₄`. Die Tiefe des
Beweisterms wächst dann nur logarithmisch.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Ein geprüfter Abschnitt von Wegen `rs`, dessen Ausgangsbasen
der Reihe nach genau die Liste `bs` bilden. -/
def RouteSection (z : BasisTree) (as : Mark.LineTable) (rs : List PlaneRoute)
    (bs : List (List ℕ)) : Prop :=
  routesCheck z as rs = true ∧ rs.map Prod.fst = bs

/-- Die Prüfung einer Verkettung zerfällt in die Prüfungen beider Teile. -/
theorem routesCheck_join (z : BasisTree) (as : Mark.LineTable)
    (rs qs : List PlaneRoute) :
    routesCheck z as (rs ++ qs) = (routesCheck z as rs && routesCheck z as qs) := by
  first
  -- Fall 1: Die Prüfung ist über `List.all` erklärt.
  | (simp only [routesCheck, List.all_append]; done)
  -- Fall 2: Die Prüfung ist rekursiv über die Liste erklärt.
  | (induction rs with
      | nil => simp [routesCheck]
      | cons r rs ih =>
        obtain ⟨b, i, ps⟩ := r
        first
        | (simp only [List.cons_append, routesCheck, ih, Bool.and_assoc]; done)
        | (simp [routesCheck, ih, Bool.and_assoc]; done))

variable {z : BasisTree} {as : Mark.LineTable}
variable {rs qs rs₁ rs₂ rs₃ rs₄ : List PlaneRoute}
variable {bs cs bs₁ bs₂ bs₃ bs₄ : List (List ℕ)}

/-- Die Prüfung eines Abschnitts ist erfolgreich. -/
theorem RouteSection.check (h : RouteSection z as rs bs) :
    routesCheck z as rs = true :=
  h.1

/-- Die Ausgangsbasen eines Abschnitts. -/
theorem RouteSection.bases (h : RouteSection z as rs bs) :
    rs.map Prod.fst = bs :=
  h.2

/-- Die Ausgangsbasen eines Abschnitts, verglichen mit einer anderen
Darstellung derselben Liste. -/
theorem RouteSection.cover (h : RouteSection z as rs bs) (he : bs = cs) :
    rs.map Prod.fst = cs :=
  h.bases.trans he

/-- Eine erfolgreiche Prüfung liefert einen Abschnitt mit den
abgelesenen Ausgangsbasen. -/
theorem RouteSection.of_check (h : routesCheck z as rs = true) :
    RouteSection z as rs (rs.map Prod.fst) :=
  ⟨h, rfl⟩

/-- Der leere Abschnitt. -/
theorem RouteSection.nil : RouteSection z as [] [] :=
  ⟨by first | rfl | simp [routesCheck], rfl⟩

/-- Übergang zu gleichen Listen von Wegen und Basen. -/
theorem RouteSection.congr (h : RouteSection z as rs bs) (hr : rs = qs)
    (hb : bs = cs) : RouteSection z as qs cs := by
  subst hr
  subst hb
  exact h

/-- Zwei Abschnitte lassen sich aneinanderfügen. -/
theorem RouteSection.append (h₁ : RouteSection z as rs bs)
    (h₂ : RouteSection z as qs cs) :
    RouteSection z as (rs ++ qs) (bs ++ cs) := by
  constructor
  · rw [routesCheck_join, Bool.and_eq_true]
    exact ⟨h₁.check, h₂.check⟩
  · rw [List.map_append, h₁.bases, h₂.bases]

/-- Vier Abschnitte in balancierter Klammerung. Durch Schachtelung
entsteht ein Baum von geringer Tiefe. -/
theorem RouteSection.append₄ (h₁ : RouteSection z as rs₁ bs₁)
    (h₂ : RouteSection z as rs₂ bs₂) (h₃ : RouteSection z as rs₃ bs₃)
    (h₄ : RouteSection z as rs₄ bs₄) :
    RouteSection z as ((rs₁ ++ rs₂) ++ (rs₃ ++ rs₄))
      ((bs₁ ++ bs₂) ++ (bs₃ ++ bs₄)) :=
  (h₁.append h₂).append (h₃.append h₄)

/-- Eine ganze Liste von Abschnitten lässt sich zusammenfügen. -/
theorem RouteSection.flatten {ss : List (List PlaneRoute)}
    {bs : List (List (List ℕ))}
    (h : List.Forall₂ (RouteSection z as) ss bs) :
    RouteSection z as ss.flatten bs.flatten := by
  induction h with
  | nil =>
    simp only [List.flatten_nil]
    exact RouteSection.nil
  | cons h _ ih =>
    simp only [List.flatten_cons]
    exact RouteSection.append h ih

end Gruppen2048.PC
