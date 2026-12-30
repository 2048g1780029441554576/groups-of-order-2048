module

public import Gruppen2048.CubicSmallTickets

/-! A complete contribution with a nontrivial parent stabilizer. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Wide.Three Support

variable {d e n t h : ℕ} {s : Family d e} {ps : Places}

structure Certificate (n t : ℕ) where
  sample : Sample n t
  gens : List Generator
  modulus : ℕ
  tickets : List Ticket

namespace Certificate

variable (C : Certificate n t)

def rows := C.sample.data.rows

def allElements (d : ℕ) :=
  C.tickets.flatMap fun a => a.cls.all d (generators C.gens)

def groupOk (d e : ℕ) (ps : Places) : Bool :=
  decide (GoodRows e n C.rows) &&
  Witness.checkRow d n e (Witness.tables d ps)
    (C.sample.witness d (Witness.tables d ps) (C.allElements d).length) &&
  C.gens.all (generatorOk d e ps C.rows) &&
  distinct C.modulus 0 ((C.allElements d).map key)

def average (d : ℕ) (f : Ticket → ℕ) :=
  (C.tickets.map fun a => (a.cls.all d (generators C.gens)).length * f a).sum /
    (C.allElements d).length

theorem reduce (hp : GoodPlaces d n ps) (hd : d ≤ 6) (hg : C.groupOk d e ps = true)
    (f : Ticket → ℕ) (hm : ∀ s : Family d e, SolveRows hp s C.rows →
      ∀ a ∈ C.tickets, ∃ P : parent s, Encodes P.val a.cls.as ∧ parentScore h P = f a) :
    GoodRows e n C.rows ∧ contribution hp e h C.rows = C.average d f := by
  simp only [groupOk, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hv, hw⟩, ht⟩, hn⟩ := hg
  refine ⟨hv,?_⟩
  rw [contribution, dite_eq_left hv]
  have hr := family_rows hp hv
  exact classes_total h (generators_ok hp hr ht) C.tickets Ticket.cls f
    (hm _ hr) hn (C.sample.bound hp hd hr hw)

def check (d e : ℕ) (ps : Places) : Bool :=
  C.groupOk d e ps && C.tickets.all fun a => a.ready d e t n ps C.rows

def value (d e h : ℕ) (ps : Places) (L : List Charts.Chart) : ℕ :=
  C.average d fun a => a.value d e h n ps C.rows L

theorem value_eq (hp : GoodPlaces d n ps) (hd : d ≤ 6) (hg : C.check d e ps = true)
    {L : List Charts.Chart} (hc : Charts.complete t h L = true) :
    GoodRows e n C.rows ∧ contribution hp e h C.rows = C.value d e h ps L := by
  obtain ⟨hg,ht⟩ := Bool.and_eq_true_iff.mp hg
  exact C.reduce hp hd hg _ fun s hr a ha =>
    a.value_eq hp hr (List.all_eq_true.mp ht _ ha) hc

theorem block (hp : GoodPlaces d n ps) (hd : d ≤ 6)
    {L : List Charts.Chart} (hc : Charts.complete t h L = true)
    (cs : List (Certificate n t)) (hg : (cs.all fun c => c.check d e ps) = true)
    {k : ℕ} (hk : (cs.map fun c => c.value d e h ps L).sum = k) :
    Result hp e h (cs.map Certificate.rows) k := by
  have he (c : Certificate n t) (ha : c ∈ cs) :=
    c.value_eq hp hd (List.all_eq_true.mp hg _ ha) hc
  constructor
  · intro r hr
    obtain ⟨c,ha,rfl⟩ := List.mem_map.mp hr
    exact (he c ha).1
  · rw [← hk, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun c ha => (he c ha).2)

#print axioms block

end Certificate

end Gruppen2048.Binary.Third.Small
