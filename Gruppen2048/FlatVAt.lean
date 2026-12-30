module
public import Gruppen2048.FlatVBased
public import Gruppen2048.FlatVQuot

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {G : Type} [Group G] {i : Index} {p : Triple i.N}

noncomputable section

def baseB (u : Param) := (triple u).inc u.1.s.i.b
def baseZ (u : Param) := (triple u).inc u.1.s.i.Z
def baseH (u : Param) := (triple u).inc u.1.s.i.H

def At (u : Param) (b z h : G) :=
  ∃ e : GroupOf u ≃* G, e (baseB u) = b ∧ e (baseZ u) = z ∧ e (baseH u) = h

theorem At.transport {D : Type} [Group D] {u : Param} {b z h : G}
    (c : At u b z h) (e : G ≃* D) : At u (e b) (e z) (e h) := by
  obtain ⟨f,hb,hz,hh⟩ := c
  exact ⟨f.trans e,congrArg e hb,congrArg e hz,congrArg e hh⟩

theorem same_group {t : Triple i.N} (h : t = p) :
    ∃ e : t.M ≃* p.M, ∀ k, e (t.inc k) = p.inc k := by
  subst t
  exact ⟨MulEquiv.refl _,fun _ => rfl⟩

theorem Ordered.at_frame (h : Ordered p) :
    ∃ u : Param, At u (p.inc i.b) (p.inc i.Z) (p.inc i.H) := by
  obtain ⟨n,hs⟩ := h.site
  let s : Site := ⟨i,h.active_index,n⟩
  obtain ⟨a,b,ha,hb⟩ := hs.split h.toValid
  have he := hs.eligible h.toValid
  rw [hb,Site.top_free] at he
  let v : Point := ⟨s,a,⟨ha,he⟩,hs.conn h.toValid⟩
  have hv : v.model b = p := Site.determine (v.fitsSite b) hs ((v.fields b).trans hb.symm)
  obtain ⟨e,hu⟩ := same_group hv
  exact ⟨(v,b),e,hu _,hu _,hu _⟩

theorem Reduced.at_frame (h : Reduced p) :
    ∃ u : Param, At u (p.inc i.b) (p.inc i.Z) (p.inc i.H) := by
  obtain ⟨t,ht,e,he⟩ := based_exists h
  obtain ⟨u,hu⟩ := ht.at_frame
  exact ⟨u,by simpa only [he] using hu.transport e⟩

variable [Finite G]

theorem present (hg : Shape G 4 3 2) (f : Frame G 6) (d : Rad f) :
    ∃ u : Param, At u f.w f.z d.h := by
  have hc : Nat.card (series G 1) = 128 := by rw [hg.size];rfl
  have hd : Nat.card G = 2^(3+1) * Nat.card (series G 1) := by
    have hu := hg.size 0
    rw [series_zero,Subgroup.card_top] at hu
    rw [hu,hc];rfl
  obtain ⟨i,⟨c⟩⟩ := entry f d
  obtain ⟨a,ha⟩ := f.chart hd
  obtain ⟨x,hx,ux⟩ := c.choose hg a (c.range hc) ha (axes 0)
  obtain ⟨y,hy,uy⟩ := c.choose hg a (c.range hc) ha (axes 1)
  obtain ⟨z,hz,uz⟩ := c.choose hg a (c.range hc) ha (axes 2)
  obtain ⟨t,ht⟩ := triple_of c.j c.inj (by rw [c.range hc];exact f.core_le) x y z
  have hs := fit_surj ht a.proj ((c.range hc).trans a.ker.symm) hx hy hz
  have hv := necessary hg c.inj (by rw [c.jb];exact f.hw) (by rw [c.jH];exact d.mem) ht hs
  have he : Nat.card t.M = Nat.card G := by rw [t.card,i.size,hd,hc];rfl
  have hr : Reduced t := ⟨hv,ux _ ht.one,uy _ ht.two,uz _ ht.three⟩
  obtain ⟨u,hu⟩ := hr.at_frame
  let e := MulEquiv.ofBijective ht.hom ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,he⟩)
  have he' (k : i.N) : e (t.inc k) = c.j k := ht.base _
  exact ⟨u,by simpa only [he',c.jb,c.jZ,c.jH] using hu.transport e⟩

end
end Gruppen2048.Flat.V
