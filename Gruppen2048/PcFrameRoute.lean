module

public import Gruppen2048.PcFrameTable

/-! Erreichbarkeitszertifikate für Familien von Bitmatrizen. Jede Matrix der Liste
außer der nullten entsteht aus einer früheren Matrix durch Verkettung mit einem
Erzeuger. Eigenschaften, die unter solchen Verkettungen erhalten bleiben,
übertragen sich dadurch von der Identität auf die gesamte Familie. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-- Prüft einen Erreichbarkeitsweg: Der Eintrag `route[i]` nennt für jedes `i ≠ 0`
einen kleineren Vorgängerindex und den Index eines Erzeugers, deren Verkettung
die `i`-te Matrix ergibt. -/
def routeCheck (n : ℕ) (ms gens : List (List ℕ)) (route : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun i =>
    i == 0 ||
      (decide ((route[i]!).1 < i) && decide ((route[i]!).2 < gens.length) &&
        (ms[i]! == (gens[(route[i]!).2]!).map (applyBits (ms[(route[i]!).1]!))))

/-- Ein Zugriff innerhalb der Listenlänge liefert ein Element der Liste. -/
theorem route_entry_mem {l : List (List ℕ)} {i : ℕ} (hi : i < l.length) :
    l[i]! ∈ l := by
  have he : l[i]! = l[i] := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [he]
  exact List.getElem_mem hi

/-- Aussage der Prüfung für einen einzelnen von null verschiedenen Index. -/
theorem routeCheck_spec {n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (hc : routeCheck n ms gens route = true) {i : ℕ} (hin : i < n) (h0 : i ≠ 0) :
    (route[i]!).1 < i ∧ (route[i]!).2 < gens.length ∧
      ms[i]! = (gens[(route[i]!).2]!).map (applyBits (ms[(route[i]!).1]!)) := by
  unfold routeCheck at hc
  have h : (i == 0 ||
      (decide ((route[i]!).1 < i) && decide ((route[i]!).2 < gens.length) &&
        (ms[i]! == (gens[(route[i]!).2]!).map
          (applyBits (ms[(route[i]!).1]!))))) = true :=
    List.all_eq_true.mp hc i (List.mem_range.mpr hin)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (eq_of_beq h) h0
  · rw [Bool.and_eq_true] at h
    obtain ⟨h12, h3⟩ := h
    rw [Bool.and_eq_true] at h12
    obtain ⟨h1, h2⟩ := h12
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, eq_of_beq h3⟩

/-- Induktion entlang eines geprüften Weges: Gilt `P` für die Identität und bleibt `P`
unter Verkettung mit Erzeugern von rechts erhalten, so gilt `P` für die ganze Familie. -/
theorem route_induct {d n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (hl : ms.length = n) (hv : ms.all (matrixValid d) = true)
    (hg : ∀ g ∈ gens, g.length = d) (he : bitMap d ms[0]! = LinearMap.id)
    (hc : routeCheck n ms gens route = true)
    (P : (Vec d →ₗ[F] Vec d) → Prop) (hi : P LinearMap.id)
    (hp : ∀ U, P U → ∀ g ∈ gens, P (U.comp (bitMap d g))) (i : Fin n) :
    P (family d n ms i) := by
  have hmain : ∀ k : ℕ, k < n → P (bitMap d ms[k]!) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hkn
      by_cases h0 : k = 0
      · rw [h0, he]
        exact hi
      · obtain ⟨h1, h2, h3⟩ := routeCheck_spec hc hkn h0
        -- Der Vorgängerindex liegt ebenfalls im gültigen Bereich.
        have hjn : (route[k]!).1 < n := lt_trans h1 hkn
        have hjl : (route[k]!).1 < ms.length := by
          rw [hl]
          exact hjn
        have hmem : gens[(route[k]!).2]! ∈ gens := route_entry_mem h2
        have hvalid : matrixValid d (ms[(route[k]!).1]!) = true :=
          matrixValid_entry hv hjl
        have hu : (ms[(route[k]!).1]!).length = d := (matrixValid_spec hvalid).1
        have hcomp := compose_cols hu (hg _ hmem)
        rw [h3, ← hcomp]
        exact hp _ (ih _ h1 hjn) _ hmem
  exact hmain i.val i.isLt

/-- Variante für verkettungsabgeschlossene Eigenschaften: Es genügt, `P` für die
Identität und für alle Erzeuger nachzuweisen. -/
theorem route_induct_comp {d n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}
    (hl : ms.length = n) (hv : ms.all (matrixValid d) = true)
    (hg : ∀ g ∈ gens, g.length = d) (he : bitMap d ms[0]! = LinearMap.id)
    (hc : routeCheck n ms gens route = true)
    (P : (Vec d →ₗ[F] Vec d) → Prop) (hi : P LinearMap.id)
    (hm : ∀ U V, P U → P V → P (U.comp V))
    (hG : ∀ g ∈ gens, P (bitMap d g)) (i : Fin n) :
    P (family d n ms i) :=
  route_induct hl hv hg he hc P hi
    (fun U hU g hgm => hm U (bitMap d g) hU (hG g hgm)) i

end Gruppen2048.PC.Plane
