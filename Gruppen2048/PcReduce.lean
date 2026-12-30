module

public import Gruppen2048.PcFamily
public import Gruppen2048.PcIsos
public import Gruppen2048.PcTerminal22

/-!
Für jede verworfene Erweiterung wird ein Isomorphismus durch Erzeugerbilder
und Urbilder belegt. Die Reduktion kann eine Obergrenze liefern, bevor die
Verschiedenheit der gewählten Vertreter bewiesen ist.
-/

@[expose] public section

namespace Gruppen2048.PC

structure Witness where
  src : ℕ
  dst : ℕ
  images : List ℕ
  pre : List ℕ

structure Batch where
  reps : List ℕ
  maps : List Witness

def Witness.check (rs : Code) (reps : List ℕ) (w : Witness) : Bool :=
  let src := liftCode rs w.src
  let dst := liftCode rs w.dst
  reps.contains w.dst && isMap src dst w.images && covers dst w.images w.pre

def Batch.check (t : Code → ℕ → Bool) (rs : Code) (c : Batch) : Bool :=
  let bs := (normalBits rs).filter (t rs)
  c.reps.all (bs.contains ·) && c.maps.all (Witness.check rs c.reps) &&
    bs.all fun b => c.reps.contains b || c.maps.any (fun w => w.src == b)

def Batch.output (rs : Code) (c : Batch) : List Code := c.reps.map (liftCode rs)

variable {G : Type} [Group G] {rs : Code} {t : Code → ℕ → Bool} {c : Batch}

theorem Witness.transfer {w : Witness} {reps : List ℕ} (h : w.check rs reps = true)
    (hs : HasCode G (liftCode rs w.src)) (hd : Realizes (liftCode rs w.dst)) :
    HasCode G (liftCode rs w.dst) := by
  obtain ⟨_, hp⟩ := hs
  obtain ⟨H, _, zs, hq⟩ := hd
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨e,_⟩ := hp.exists_mulEquiv_of_covers hq (by simp) h.1.2 h.2
  exact ⟨_,hq.map_equiv e.symm⟩

theorem normal_sound (hb : Bounded rs) {b : ℕ} (h : b ∈ normalBits rs) :
    Realizes (liftCode rs b) := ((mem_solutions hb b _).mp h).2.1

theorem Batch.rep_mem (h : c.check t rs = true) {b : ℕ} (hm : b ∈ c.reps) :
    b ∈ normalBits rs ∧ t rs b = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_filter] at h
  exact h.1.1 b hm

theorem Batch.reduce (hb : Bounded rs) (h : c.check t rs = true) {b : ℕ}
    (hm : b ∈ normalBits rs) (ht : t rs b = true) (hs : HasCode G (liftCode rs b)) :
    ∃ ss ∈ c.output rs, HasCode G ss := by
  have hc := h
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_filter,
    Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hc
  rcases hc.2 b ⟨hm,ht⟩ with hr | ⟨w, hw, rfl⟩
  · exact ⟨_, List.mem_map.mpr ⟨_,hr,rfl⟩, hs⟩
  · have hh := hc.1.2 w hw
    have hr : w.dst ∈ c.reps := by
      simpa only [Witness.check, Bool.and_eq_true, List.contains_iff_mem] using
        (show c.reps.contains w.dst = true from (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp hh).1).1)
    exact ⟨_,List.mem_map.mpr ⟨_,hr,rfl⟩, w.transfer hh hs (normal_sound hb (rep_mem h hr).1)⟩

/-- Ein korrekter Test entscheidet die Verlängerung des Profils. -/
def Ready (p : List ℕ) (t : Code → ℕ → Bool) (rs : Code) : Prop :=
  Bounded rs ∧ ∀ {G : Type} [Group G] {b : ℕ} {ys : List G} {z : G},
    Presents (liftCode rs b) (ys ++ [z]) →
      (HasShape G (p ++ [1]) ↔ t rs b = true) ∧
      (t rs b = true → ∀ v : G, v ∈ series G p.length ↔ v = 1 ∨ v = z)

variable {p : List ℕ}

theorem split_lift {b : ℕ} (h : HasCode G (liftCode rs b)) :
    ∃ (ys : List G) (z : G), Presents (liftCode rs b) (ys ++ [z]) := by
  obtain ⟨ws,hw⟩ := h
  have hn : ws ≠ [] := by
    intro he
    have hl := hw.rels.length
    simp [he] at hl
  obtain ⟨ys,z,rfl⟩ := exists_eq_append_singleton ws hn
  exact ⟨ys,z,hw⟩

theorem Ready.output_cover [Finite G] (hr : Ready p t rs) (h : c.check t rs = true)
    (hg : HasShape G (p ++ [1])) (hc : HasCode (G ⧸ series G p.length) rs) :
    ∃ ss ∈ c.output rs, HasCode G ss := by
  obtain ⟨ss,hm,hs⟩ := hg.from_parent hr.1 hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  obtain ⟨ys,z,hp⟩ := split_lift hs
  exact Batch.reduce hr.1 h hb ((hr.2 hp).1.mp hg) hs

theorem Ready.output_sound (hr : Ready p t rs) (h : c.check t rs = true)
    {ss : Code} (hm : ss ∈ c.output rs) :
    Bounded ss ∧ ∃ (H : Type) (_ : Group H) (xs : List H) (y : H),
      Presents ss (xs ++ [y]) ∧ HasShape H (p ++ [1]) ∧
      ∀ v : H, v ∈ series H p.length ↔ v = 1 ∨ v = y := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hm,ht⟩ := Batch.rep_mem h hb
  obtain ⟨H, _, ws, hp⟩ := normal_sound hr.1 hm
  obtain ⟨xs,y,hq⟩ := split_lift (G := H) (rs := rs) (b := b) ⟨ws,hp⟩
  exact ⟨liftCode_bounded hr.1 b, H, _, xs, y, hq, (hr.2 hq).1.mpr ht, (hr.2 hq).2 ht⟩

end Gruppen2048.PC
