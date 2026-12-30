module

public import Gruppen2048.LayerRootRowSwitchCuts

/-! Single trials need no extra matrices. Plane trials use the four stored slices. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Project

variable {ts us : List Ticket} {ss : List Slices}

def planes : List Ticket → List Slices → Bool
  | [], [] => true
  | (.one _)::ts, ss => planes ts ss
  | t::ts, s::ss => verified t s && planes ts ss
  | _, _ => false

def CutData (ts : List Ticket) := ∀ t ∈ ts, ∃ s, verified t s = true

theorem CutData.append (ht : CutData ts) (hu : CutData us) : CutData (ts ++ us) := by
  intro t h
  exact (List.mem_append.mp h).elim (ht t) (hu t)

theorem CutData.checked (h : planes ts ss = true) : CutData ts := by
  induction ts generalizing ss with
  | nil => simp [CutData]
  | cons t ts ih =>
    cases t with
    | one a =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨⟨[],[],[],[]⟩,rfl⟩
      · exact ih (by simpa only [planes] using h : planes ts ss = true) t ht
    | two a l r e o =>
      cases ss with
      | nil => simp [planes] at h
      | cons s ss =>
        simp only [planes,Bool.and_eq_true] at h
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact ⟨s,h.1⟩
        · exact ih h.2 t ht

noncomputable def CutData.sample (h : CutData ts) (ht : ts.all Ticket.good = true) (t : Ticket)
    (hx : t ∈ ts) : Sample t :=
  sampleOf (List.all_eq_true.mp ht t hx) (h t hx).choose_spec

theorem CutData.exact (h : CutData ts) (ht : ts.all Ticket.good = true) (t : Ticket)
    (hx : t ∈ ts) : t.cut.points = Nat.card (h.sample ht t hx).domain :=
  (Ticket.correct (List.all_eq_true.mp ht t hx)).trans (Sample.card _).symm

#print axioms CutData.checked
#print axioms CutData.exact

end Project

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
