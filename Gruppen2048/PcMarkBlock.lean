module

public import Gruppen2048.PcMarkStage

/-!
# Gemeinsame Prüfung der Nachfolger eines Elterncodes

Ein `Branch` sammelt die einmal geprüften Voraussetzungen zur Normierung
und zum Profil sämtlicher Vertreter einer Charge. Ein `Block` nennt die
für den Vergleich relevanten Vertreter und prüft jeweils die Bahn eines
Vertreters gegen alle nachfolgenden. Für das letzte Element entfällt
die Bahnprüfung.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

structure Branch (p : List ℕ) (rs : Code) (gs : Moves) (d : ℕ) (bs : List ℕ) : Prop where
  h : Marked p rs gs
  ht : deltaCheck rs d = true
  normal : ∀ b ∈ bs, b ∈ normalBits rs
  shape : ∀ b ∈ bs, ∀ {G : Type} [Group G], HasCode G (liftCode rs b) → HasShape G (p ++ [1])

inductive Block (rs : Code) (gs : Moves) (bs : List ℕ) : List ℕ → Prop
  | nil : Block rs gs bs []
  | single {b : ℕ} (hm : b ∈ bs) : Block rs gs bs [b]
  | cons {b : ℕ} {rest : List ℕ} {o : Orbit} (hm : b ∈ bs)
      (ho : o.check rs gs b = true)
      (hne : (rest.all fun a => o.points.all (fun s => s.tag != a)) = true)
      (tail : Block rs gs bs rest) : Block rs gs bs (b :: rest)

variable {p : List ℕ} {rs : Code} {gs : Moves} {d b a : ℕ} {bs active : List ℕ}
  {t : Code → ℕ → Bool} {c : Batch} {o : Orbit}

theorem Marked.branch (h : Marked p rs gs) (hr : Ready p t rs)
    (hc : c.check t rs = true) (ht : deltaCheck rs d = true) :
    Branch p rs gs d c.reps where
  h := h
  ht := ht
  normal := fun _ hm => (Batch.rep_mem hc hm).1
  shape := by
    intro b hm G inst hg
    obtain ⟨ys,z,hp⟩ := split_lift hg
    exact ((hr.2 hp).1).mpr (Batch.rep_mem hc hm).2

theorem Branch.child (br : Branch p rs gs d bs) (hm : b ∈ bs)
    (ho : o.check rs gs b = true) :
    Marked (p ++ [1]) (liftCode rs b) (moves rs d o.autos) := by
  obtain ⟨H,_,hh,hc⟩ := br.h.sound
  have hn := br.normal _ hm
  obtain ⟨K,_,xs,hp⟩ := normal_sound br.h.bound hn
  have hq : HasCode K (liftCode rs b) := ⟨xs,hp⟩
  exact ⟨liftCode_bounded br.h.bound b,⟨K,_,br.shape _ hm hq,hq⟩,
    Orbit.full ho br.h.full br.ht br.h.bound hh hc hn (br.shape _ hm)⟩

theorem Branch.apart (br : Branch p rs gs d bs) (hb : b ∈ bs) (ha : a ∈ bs)
    (ho : o.check rs gs b = true) (hne : o.points.all (fun s => s.tag != a) = true) :
    Apart (liftCode rs b) (liftCode rs a) := by
  intro G inst hx hy
  obtain ⟨H,_,hh,hc⟩ := br.h.sound
  obtain ⟨ys,z,hp⟩ := split_lift hx
  obtain ⟨ws,u,hq⟩ := split_lift hy
  obtain ⟨s,hs,he⟩ := (Orbit.classify ho br.h.full br.ht br.h.bound hh hc
    (br.shape _ hb hx) hp (br.normal _ ha) hq).1
  exact (bne_iff_ne.mp (List.all_eq_true.mp hne s hs)) he

theorem Block.mem (h : Block rs gs bs active) (ha : a ∈ active) : a ∈ bs := by
  induction h with
  | nil => contradiction
  | single hm => exact (List.mem_singleton.mp ha).symm ▸ hm
  | cons hm _ _ _ ih =>
    rcases List.mem_cons.mp ha with rfl | he
    · exact hm
    · exact ih he

theorem Branch.block (br : Branch p rs gs d bs) (h : Block rs gs bs active) :
    (active.map (liftCode rs)).Pairwise Apart := by
  induction h with
  | nil => exact .nil
  | single => exact List.pairwise_singleton _ _
  | cons hm ho hne tail ih =>
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro ss hs
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    exact br.apart hm (tail.mem ha) ho (List.all_eq_true.mp hne a ha)

theorem Marked.reports (h : Marked p rs gs) (active : List ℕ) :
    Reports p rs (active.map (liftCode rs)) := by
  obtain ⟨H,_,hh,hc⟩ := h.sound
  intro G inst fin hg ss hs hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hs
  exact HasCode.parent_unique hg h.bound hh hc hp

theorem Branch.reports (br : Branch p rs gs d bs) (active : List ℕ) :
    Reports p rs (active.map (liftCode rs)) :=
  br.h.reports active

end Gruppen2048.PC.Mark
