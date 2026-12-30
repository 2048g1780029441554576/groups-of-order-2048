module

public import Gruppen2048.PcBase22Shape
public import Gruppen2048.PcDoubleLast
public import Gruppen2048.PcTerminal

/-!
# Vertreter vor der zweidimensionalen letzten Schicht

Für zwei aufeinanderfolgende Projektionen G → H → K wird die letzte
Schicht von K zunächst nach H und dann nach G zurückgezogen. Im letzten
Schritt können zu den Elementen der Reihe noch zentrale Kernfaktoren
mit Quadrat eins hinzukommen. Diese Faktoren ändern die Testwerte nicht.
-/

@[expose] public section

namespace Gruppen2048.PC

variable {G H K : Type} [Group G] [Group H] [Group K] {u v z : G}

/-- Die vier Vertreter der Schicht in K genügen nach beiden Hebungen.
Der Kern der ersten Projektion G → H muss dazu nicht in der letzten
Schicht von G liegen. -/
theorem double_tail_of_projection {k : ℕ} (π : G →* H) (hπ : Function.Surjective π)
    (ρ : H →* K) (hρ : Function.Surjective ρ) (hr : ρ.ker = series H (k+1))
    (hm : ∀ w : K, w ∈ series K k ↔
      w = 1 ∨ w = ρ (π u) ∨ w = ρ (π v) ∨ w = ρ (π u) * ρ (π v))
    (hz : z ≠ 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ x : G, π x = 1 ↔ x = 1 ∨ x = z) (hb : series G (k+2) = ⊥) :
    π u ∈ series H k ∧ π v ∈ series H k ∧
    (∀ x : G, x ∈ series G k → ∃ a : G, (a = 1 ∨ a = u ∨ a = v ∨ a = u*v) ∧
      (a⁻¹*x)^2 = 1 ∧ a⁻¹*x ∈ Subgroup.center G) := by
  have pre (w : H) (hw : ρ w ∈ series K k) : w ∈ series H k := by
    rw [← series_map ρ hρ k] at hw
    obtain ⟨t,ht,he⟩ := Subgroup.mem_map.mp hw
    have hd : t⁻¹ * w ∈ series H (k+1) := by
      rw [← hr, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    simpa only [mul_inv_cancel_left] using
      (series H k).mul_mem ht (series_antitone (Nat.le_succ k) hd)
  refine ⟨pre _ ((hm _).mpr (Or.inr (Or.inl rfl))),
    pre _ ((hm _).mpr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
  intro x hx
  have hπx : π x ∈ series H k := by
    rw [← series_map π hπ k]
    exact Subgroup.mem_map_of_mem π hx
  have hρx : ρ (π x) ∈ series K k := by
    rw [← series_map ρ hρ k]
    exact Subgroup.mem_map_of_mem ρ hπx
  have he : ∃ a : G, (a = 1 ∨ a = u ∨ a = v ∨ a = u*v) ∧ ρ (π a) = ρ (π x) := by
    rcases (hm _).mp hρx with h | h | h | h
    · exact ⟨1, Or.inl rfl, by rw [map_one, map_one, h]⟩
    · exact ⟨u, Or.inr (Or.inl rfl), h.symm⟩
    · exact ⟨v, Or.inr (Or.inr (Or.inl rfl)), h.symm⟩
    · exact ⟨u*v, Or.inr (Or.inr (Or.inr rfl)), by rw [map_mul, map_mul, h]⟩
  obtain ⟨a,ha,he⟩ := he
  refine ⟨a,ha,?_⟩
  have hd : π (a⁻¹*x) ∈ series H (k+1) := by
    rw [← hr, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, he, inv_mul_cancel]
  rw [← series_map π hπ (k+1)] at hd
  obtain ⟨d,hdr,hd⟩ := Subgroup.mem_map.mp hd
  obtain ⟨hs,hcen⟩ := (series_succ_eq_bot_iff (k+1)).mp hb
  rcases eq_or_eq_mul_of_map_eq π z hk hd.symm with h | h
  · rw [h]
    exact ⟨hs d hdr,hcen hdr⟩
  · rw [h, central_mul_sq (sq_of_ker_pair π hz hk) hc d]
    exact ⟨hs d hdr,(Subgroup.center G).mul_mem hc (hcen hdr)⟩

/-- Spezialisierung auf die erste Hebung aus einem der drei Basiscodes
für das Profil [2,2]. Die Präsentation von G selbst wird nicht benötigt. -/
theorem Presents.double_tail {w a : ℕ} {s t y : G} {s' t' u' v' y' : H}
    (hp : Presents (liftCode (base22 w) a) [s',t',u',v',y'])
    (hw : w ∈ [7,5,1]) (hh : HasShape H [2,2,1])
    (π : G →* H) (hπ : Function.Surjective π)
    (hmap : [s,t,u,v,y].map π = [s',t',u',v',y'])
    (hz : z ≠ 1) (hc : z ∈ Subgroup.center G)
    (hk : ∀ x : G, π x = 1 ↔ x = 1 ∨ x = z) (hb : series G 3 = ⊥) :
    π u ∈ series H 1 ∧ π v ∈ series H 1 ∧
    (∀ x : G, x ∈ series G 1 → ∃ a : G, (a = 1 ∨ a = u ∨ a = v ∨ a = u*v) ∧
      (a⁻¹*x)^2 = 1 ∧ a⁻¹*x ∈ Subgroup.center G) := by
  have : Finite H := hp.finite
  obtain ⟨L, _, xs, hq⟩ := base22_realizes hw
  obtain ⟨S,T,U,V,rfl⟩ := List.length_eq_four.mp hq.rels.length
  obtain ⟨ρ,hρ,hgen,hy,_,hker⟩ := hq.project (ys := [s',t',u',v']) (z := y') hp
    (base22_bounded hw) (liftCode_ok _ a)
  have hh' : HasShape H ([2,2] ++ [1]) := hh
  have hr : ρ.ker = series H 2 :=
    hh'.ker_eq (hq.base22_shape hw) ρ hρ (card_ker_of_pair ρ hy hker)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap hgen
  have hu : ρ (π u) = U := by rw [hmap.2.2.1, hgen.2.2.1]
  have hv : ρ (π v) = V := by rw [hmap.2.2.2.1, hgen.2.2.2]
  exact double_tail_of_projection (k := 1) π hπ ρ hρ hr
    (by rw [hu,hv]; exact hq.base22_mem hw) hz hc hk hb

end Gruppen2048.PC
