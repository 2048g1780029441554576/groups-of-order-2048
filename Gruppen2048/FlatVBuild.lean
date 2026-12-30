module
public import Gruppen2048.FlatVUse

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {s : Site} {i : Index} {a b : Form}

theorem Site.create (h : s.conn) (hf : FreeH s.i a) (hu : s.eligible (s.data a b)) :
    ∃ p : Triple s.i.N, s.Matches p ∧ actual p = s.data a b ∧ Valid p := by
  obtain ⟨hr,hs,ht,h₁,h₂,h₃,hd,hw⟩ := (s.eligible_iff _).mp hu
  rw [meets_iff] at h₁ h₂ h₃
  let v := s.data a b
  let r : Step s.i.N := ⟨act s.x,v.r,hr,varied_cross hf b 0⟩
  let u : Step s.i.N := ⟨act s.y,v.s,hs,varied_cross hf b 2⟩
  let t : Step s.i.N := ⟨act s.z,v.t,ht,varied_cross hf b 5⟩
  let p : Triple s.i.N := ⟨r,u,t,v.d,v.e,v.f,
    ⟨h.1.varied s.hi hf b 1,h₁.1,h₁.2⟩,⟨h.2.1.varied s.hi hf b 3,h₂.1,h₂.2⟩,
    ⟨h.2.2.varied s.hi hf b 4,h₃.1,h₃.2⟩,hd⟩
  have he : rows p = s.rels (s.data a b) := by
    rw [Site.rels,val_Z,val_Z,val_Z];rfl
  have hh {j : Index} {r s : Step j.N} (h : r.α = s.α) (hu : Mild s) : Mild r :=
    ⟨by rw [h];exact hu.odd,by rw [h];exact hu.phi,
      fun n hn hl => by rw [h];exact hu.floor _ hn hl⟩
  refine ⟨p,⟨rfl,rfl,rfl⟩,rfl,⟨⟨hh (s:=solo s.x) rfl (act_normal s.hi _).1,
    hh (s:=solo s.y) rfl (act_normal s.hi _).1,hh (s:=solo s.z) rfl (act_normal s.hi _).1,?_⟩,?_⟩⟩
  · rw [he]
    intro k hk
    simp only [Site.rels,List.mem_cons,List.mem_nil_iff,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact vary_phi (single s.x).2.1 a b 0
    · exact vary_phi (single s.y).2.1 a b 2
    · exact vary_phi (single s.z).2.1 a b 5
    · exact vary_phi (anchor_phi s.hi s.x s.y) a b 1
    · exact vary_phi (anchor_phi s.hi s.x s.z) a b 3
    · exact vary_phi (anchor_phi s.hi s.y s.z) a b 4
    · exact diff_phi s.hi _
    · exact diff_phi s.hi _
    exact diff_phi s.hi _
  change Wide (rows p)
  rwa [he]

theorem Site.determine {p q : Triple s.i.N} (h : s.Matches p) (k : s.Matches q)
    (hu : actual p = actual q) : p = q := by
  have hs {i : Index} {r t : Step i.N} (he : r.α = t.α) (hq : r.q = t.q) : r = t := by
    cases r;cases t;congr
  have hr := hs (h.1.trans k.1.symm) (congrArg Six.r hu)
  have hy := hs (h.2.1.trans k.2.1.symm) (congrArg Six.s hu)
  have hz := hs (h.2.2.trans k.2.2.symm) (congrArg Six.t hu)
  have he : p.d = q.d := congrArg Six.d hu
  have hf : p.e = q.e := congrArg Six.e hu
  have hg : p.f = q.f := congrArg Six.f hu
  cases p;cases q;congr
end Gruppen2048.Flat.V
