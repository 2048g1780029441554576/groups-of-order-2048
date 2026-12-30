module
public import Gruppen2048.FlatLFits
public import Gruppen2048.FlatLBasis

@[expose] public section
namespace Gruppen2048.Flat.L
open Binary
set_option maxHeartbeats 2000000
set_option Elab.async false

set_option linter.concreteInstances false
variable [LayerFacts] [MoveFacts]

theorem from_root {a : Data 4} {c : Row} {q : Form} (f : a.M ≃* (root c q).M) :
    ∃ s, row s = c ∧ Fits s q a := by
  obtain ⟨l,u,y,hu,m,v,hv,n,w,hw,hb⟩ := Data.reduce f
  obtain ⟨s,hs,h₁⟩ := (at_start c q).next hu
  obtain ⟨t,ht,h₂⟩ := h₁.next hv
  obtain ⟨r,hr,h₃⟩ := h₂.next hw
  exact ⟨r,by rw [hr,ht,hs,(start_ok _).1],h₃.linear hb⟩

theorem reach (s : Node) (q : Form) :
    ∃ a : Data 4, Fits s q a ∧ Nonempty (a.M ≃* (root (row s) q).M) := by
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    rcases path s with h|⟨hp,he,ht,hk⟩
    · refine ⟨root (row s) q,?_,⟨MulEquiv.refl _⟩⟩
      exact (congrArg (fun t => Fits t q (root (row s) q)) h).mpr (at_start _ _)
    obtain ⟨a,ha,⟨f⟩⟩ := ih _ hp
    obtain ⟨y,hy⟩ := (ha.full _).mpr ht
    obtain ⟨b,hb,g,_⟩ := a.perform (via s) y hy (by rw [ha.1]; exact he.2)
    refine ⟨b,ha.step hb hk,?_⟩
    rw [hk.1]
    exact ⟨g.trans f⟩

theorem unshift (s : Node) (r : Form) :
    ∃ q, ∀ x, valQ r x = (valQ q x ^^ shift s (pfx x)) := by
  obtain ⟨a,⟨_,L,_,h⟩,_⟩ := reach s r
  obtain ⟨q,hq⟩ := pull_Q a.q L
  refine ⟨q,fun x => ?_⟩
  have he : valQ q x = (valQ r x ^^ shift s (pfx x)) := (hq x).trans (h x)
  rw [he]
  simp [Bool.xor_assoc]

theorem to_root (a : Data 4) : ∃ c v, Nonempty ((root c (form v)).M ≃* a.M) := by
  obtain ⟨s,r,⟨f⟩⟩ := to_standard a
  obtain ⟨q,hq⟩ := unshift s r
  obtain ⟨v,rfl⟩ := form_surj q
  obtain ⟨b,⟨hi,L,hL,hb⟩,⟨g⟩⟩ := reach s (form v)
  have he : b.Linear (standard s r) := ⟨hi.symm,L,fun x => (hL x).symm,
    fun x => (hq x).trans (hb x).symm⟩
  obtain ⟨e⟩ := Data.linear_iso he
  exact ⟨_,v,⟨(g.symm.trans e.symm).trans f⟩⟩

end Gruppen2048.Flat.L
