module

public import Gruppen2048.LayerSwitchFlags
public import Gruppen2048.LayerOrbCover

/-! Jeder Rahmen über dem Elternteil lässt sich für jeden gegebenen
Elternpfeil eindeutig in die Darstellung als Marke und Ebene ziehen. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Wide
variable {d e h : ℕ} {s t : Family d e} {P : First d} {Q : First e}

theorem Tensor.core_pull (hq : ∀ x, Q (quad s x) = quad t (P x)) (m : Tensor t) :
    (pull P Q hq m).core = m.core.map (solveMove P Q hq).toLinearMap := by
  unfold pull core
  rw [Submodule.map_sup,Submodule.map_span,Set.image_singleton,
    LinearMap.range_comp,LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]
  rfl

namespace Flags
open Tensor

theorem atPlane (U : Planes s h) (r : Next (datum U) 1) :
    ∃ f : Flags s h, based f = ⟨datum U,r⟩ := by
  let m : Mark s := ⟨ofNext _ r, ofNext_good _ _⟩
  have hc : m.val.core ≤ U.val :=
    ((occurs (datum U) m.val).mp ⟨r,rfl⟩).2.trans_eq (space U)
  let f : Flags s h := ⟨m,U,hc⟩
  have he : (realize f).choose = r := ofNext_injective (datum U) (based_eq f)
  exact ⟨f,congrArg (fun z : Next (datum U) 1 => (⟨datum U,z⟩ : Frame d e h 1)) he⟩

theorem over (s : Family d e) : Orb.Over (based (s := s) (h := h)) s := by
  intro U r
  obtain ⟨f,hf⟩ := atPlane U r
  exact ⟨f,1,hf ▸ Link.refl _⟩

theorem above (r : Frame d e h 1) (hq : ∀ x, Q (quad s x) = quad r.1.s (P x)) :
    ∃ f : Flags s h, Link (based f) r P := by
  obtain ⟨U,Z,p⟩ := lift_parent s r.1 P Q hq
  obtain ⟨f,hf⟩ := atPlane U (Orb.pull p r.2)
  exact ⟨f,by rw [hf]; exact Orb.pull_link p r.2⟩

theorem quad_of_link {a b : Frame d e h 1} (hl : Link a b P) :
    ∃ Q : First e, ∀ x, Q (quad a.1.s x) = quad b.1.s (P x) := by
  obtain ⟨Q,_,_,hp,_⟩ := hl
  exact ⟨Q,hp.quad_eq⟩

theorem same {f g : Flags s h} (hl : Link (based f) (based g) 1) : f = g := by
  obtain ⟨hm,hU⟩ := (link_iff f g 1 1 (fun _ => rfl)).mp hl
  have h1 : g.1 = f.1 := by
    apply Subtype.ext
    exact hm
  have h2 : g.2.val = f.2.val := by
    apply Subtype.ext
    have hi : (solveMove (s := s) (t := s) 1 1 (fun _ => rfl)).toLinearMap = LinearMap.id :=
      LinearMap.ext fun _ => rfl
    rwa [hi,Submodule.map_id] at hU
  obtain ⟨a,u⟩ := f
  obtain ⟨b,v⟩ := g
  change b = a at h1
  subst b
  exact congrArg (Sigma.mk a) (Subtype.ext h2.symm)

theorem unique {r : Frame d e h 1} {f g : Flags s h} (hf : Link (based f) r P)
    (hg : Link (based g) r P) : f = g :=
  same (by simpa only [inv_mul_cancel] using hf.trans hg.symm)

theorem transport (r : Frame d e h 1) (hq : ∀ x, Q (quad s x) = quad r.1.s (P x)) :
    ∃! f : Flags s h, Link (based f) r P := by
  obtain ⟨f,hf⟩ := above r hq
  exact ⟨f,hf,fun _ hg => unique hg hf⟩

#print axioms over
#print axioms transport
end Flags

namespace Mark
open Flags

def carries (m : Mark s) (n : Mark t) (P : First d) :=
  ∃ (Q : First e) (hq : ∀ x, Q (quad s x) = quad t (P x)),
    Tensor.pull P Q hq n.val = m.val

abbrev H (m : Mark s) := {P : First d // carries m m P}

noncomputable def frame (m : Mark s) (U : Rooms m h) : Frame d e h 1 := based ⟨m,U⟩

theorem of_link {m : Mark s} {n : Mark t} {U : Rooms m h} {V' : Rooms n h}
    (hl : Link (frame m U) (frame n V') P) : carries m n P := by
  obtain ⟨Q,hq⟩ := quad_of_link hl
  exact ⟨Q,hq,((link_iff _ _ P Q hq).mp hl).1⟩

theorem pullback {m : Mark s} {n : Mark t} (hp : carries m n P) (U : Rooms n h) :
    ∃! V' : Rooms m h, Link (frame m V') (frame n U) P := by
  obtain ⟨Q,hq,he⟩ := hp
  obtain ⟨⟨a,V'⟩,hl⟩ := above (frame n U) hq
  have ha : a = m := Subtype.ext (((link_iff ⟨a,V'⟩ ⟨n,U⟩ P Q hq).mp hl).1.symm.trans he)
  subst a
  exact ⟨V',hl,fun W hW => eq_of_heq (Sigma.mk.inj (unique (f := ⟨m,W⟩)
    (g := ⟨m,V'⟩) hW hl)).2⟩

#print axioms pullback
end Mark
end Gruppen2048.Binary.Fourth.Layer.Switch
