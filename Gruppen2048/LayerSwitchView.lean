module

public import Gruppen2048.LayerSwitchCatalog
public import Gruppen2048.LayerRootAction

/-! Eine Marke aus einem einzelnen Rahmen des geprüften Katalogs gewinnen.
Die Liste kurzer Elternwechsel reicht auch bei unbenutzten Argumenten. -/

@[expose] public section
namespace Gruppen2048.Binary.Fourth.Layer.Switch

open Third Third.Wide Third.Pairing Third.Support Orb Root
variable {d e h : ℕ} {s : Family d e}

def view (a : Frame d e h 1) : Mark a.1.s :=
  ⟨Tensor.ofNext _ a.2,Tensor.ofNext_good _ _⟩

namespace Mark

theorem carries_self (m : Mark s) : m.carries m 1 := ⟨1,fun _ => rfl,rfl⟩

theorem assign {m : Mark s} {a : Frame d e h 1} {P : First d}
    (hc : m.carries (view a) P) : ∃ U : Rooms m h, Link (m.frame U) a P := by
  obtain ⟨Q,hq,he⟩ := hc
  obtain ⟨⟨b,U⟩,hl⟩ := Flags.above a hq
  have hb : b = m := by
    obtain ⟨R,Z,u,p,hT,hC⟩ := hl
    have : R = Q := middle_match_unique s a.1.s P R Q p.quad_eq hq
    subst R
    apply Subtype.ext
    have he' := (Tensor.pull_iff p (Flags.based ⟨b,U⟩).2 a.2).mpr
      ⟨fun z => congrArg Multiplicative.toAdd ((top_id u _).symm.trans (hT z)),
       fun x z => congrArg Multiplicative.toAdd ((top_id u _).symm.trans (hC x z))⟩
    exact (Flags.based_eq ⟨b,U⟩).symm.trans (he'.symm.trans he)
  subst b
  exact ⟨U,hl⟩

theorem represents (a : Frame d e h 1) : ∃ U : Rooms (view a) h, Link ((view a).frame U) a 1 :=
  assign (carries_self _)

theorem assign_back {m : Mark s} {a : Frame d e h 1} {P : First d}
    (hc : (view a).carries m P) (U : Rooms m h) :
    ∃ V' : Rooms m h, key (m.frame V') = key a := by
  obtain ⟨W,hw,_⟩ := pullback hc U
  have he := of_link hw.symm
  obtain ⟨V',hv⟩ := assign (a := a) he
  exact ⟨V',key_eq.mpr ⟨_,hv⟩⟩

theorem short {m n : Mark s} (U : Rooms n h) {ps : List Root.PQ}
    (ha : Root.Action s ps) {P : First d} (hp : m.carries n P) :
    ∃ x, ∃ hx : x ∈ ps, Tensor.pull (pick d x.1) (pick e x.2)
      (ha.valid x hx).quad_eq n.val = m.val := by
  obtain ⟨V',hv,_⟩ := pullback hp U
  obtain ⟨Q,hq⟩ := Flags.quad_of_link hv
  obtain ⟨x,hx,he⟩ := ha.all P ((middle_match_iff _ _ _).mpr ⟨Q,hq⟩)
  have hr := he.link (b := n.frame U) rfl hv
  exact ⟨x,hx,((Flags.link_iff _ _ _ _ (ha.valid x hx).quad_eq).mp hr).1⟩

#print axioms assign
#print axioms assign_back
#print axioms short
end Mark

end Gruppen2048.Binary.Fourth.Layer.Switch
