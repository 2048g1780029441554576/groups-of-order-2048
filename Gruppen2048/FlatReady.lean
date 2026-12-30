module

public import Gruppen2048.FlatSharp
public import Gruppen2048.FlatQTotal

/-! Schnittstelle für den Tabellenbeweis. Die zwei kleinen Ranggrenzen
gelten unabhängig von der Anzahl der Erzeuger. Die letzten Äquivalenzen
isolieren den noch fehlenden Vergleich unmarkierter Klassen. -/

@[expose] public section

namespace Gruppen2048.Flat

variable {G : Type} [Group G] [Finite G] {d : ℕ}

theorem Shape.short_image (s : Shape G (d+1) 2 1) :
    ∃ (p : Frame G 5) (m : Image p d), m.j ≤ 2 ∧ m.Full ∧
      ∃ γ l, (Table.short γ l).Matches p.core := by
  obtain ⟨p,m,h,t⟩ := s.three
  exact ⟨p,m,m.sharp3 s.plane_size,h,t⟩

theorem Shape.long_image (s : Shape G (d+1) 2 2) :
    ∃ (p : Frame G 6) (m : Image p d), m.j ≤ 3 ∧ m.Full ∧
      ∃ κ γ η l, (Table.long κ γ η l).Matches p.core := by
  obtain ⟨p,m,h,t⟩ := s.four
  exact ⟨p,m,m.sharp4 s.plane_size,h,t⟩

theorem remaining_62111 : profileCount [6,2,1,1,1] =
    Nat.card (Chain.FallTypes 0 6 1) + Nat.card Mask.Data3 ↔
    Nat.card (Labels 6 2 1) = Nat.card Mask.Data3 := by
  rw [sum_62111,Nat.add_right_inj]

theorem remaining_521111 : profileCount [5,2,1,1,1,1] =
    Nat.card (Chain.FallTypes 0 5 1) + Nat.card Mask.Data4 ↔
    Nat.card (Labels 5 2 2) = Nat.card Mask.Data4 := by
  rw [sum_521111,Nat.add_right_inj]

end Gruppen2048.Flat
