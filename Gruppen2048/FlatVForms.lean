module
public import Gruppen2048.FlatVTop
public import Gruppen2048.FlatVBuild

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {s : Site} {i : Index}

theorem rank_last (s : Site) (a b : Form) :
    Wide (s.rels (s.data a b)) ↔ Wide (s.rels (s.data a 0)) := by
  have hh (k : s.i.N) (j : ℕ) :
      Index.mark (vary k a b j) = Index.mark (vary k a 0 j) ∧
        (vary k a b j).flag = (vary k a 0 j).flag := by
    conv => lhs;lhs;arg 1;rw [vary_last]
    conv => rhs;lhs;arg 1;rw [vary_last]
    exact last_bits _ _
  simp only [Site.rels,Site.data,Six.varyAll,Wide,List.mem_cons,List.mem_nil_iff,or_false]
  simp [(hh _ _).1,(hh _ _).2]

theorem Site.top_free (s : Site) (a b : Form) :
    s.eligible (s.data a b) ↔ s.eligible (s.data a 0) := by
  rw [s.eligible_iff,s.eligible_iff,rank_last]
  have adjust (k : s.i.N) (j : ℕ) := vary_last k a b j
  simp only [Site.data,Six.varyAll,adjust,last_meets,last_diamond]
  simp only [last_act,last_inj]

structure Point where
  s : Site
  a : Form
  ok : s.accepts a
  link : s.conn

namespace Point
variable (v : Point) (b : Form)

theorem available : ∃ t : Triple v.s.i.N, v.s.Matches t ∧
    actual t = v.s.data v.a b ∧ Valid t :=
  Site.create v.link v.ok.1 ((v.s.top_free v.a b).mpr v.ok.2)

noncomputable def model := (v.available b).choose
theorem fitsSite : v.s.Matches (v.model b) := (v.available b).choose_spec.1
theorem fields : actual (v.model b) = v.s.data v.a b := (v.available b).choose_spec.2.1
theorem valid : Valid (v.model b) := (v.available b).choose_spec.2.2
theorem shape : Shape (v.model b).M 4 3 2 := (v.valid b).shape

end Point

theorem form_iff {G : Type} [Group G] [Finite G] : Shape G 4 3 2 ↔
    ∃ (v : Point) (b : Form), Nonempty ((v.model b).M ≃* G) := by
  constructor
  · intro hg
    obtain ⟨s,t,hs,ht,he⟩ := site_iff.mp hg
    obtain ⟨a,b,ha,hb⟩ := hs.split ht.toValid
    have hu := hs.eligible ht.toValid
    rw [hb,s.top_free] at hu
    let v : Point := ⟨s,a,⟨ha,hu⟩,hs.conn ht.toValid⟩
    have hv : v.model b = t := Site.determine (v.fitsSite b) hs ((v.fields b).trans hb.symm)
    exact ⟨v,b,by rw [hv];exact he⟩
  rintro ⟨v,b,⟨e⟩⟩
  exact (v.shape b).iso e

#print axioms form_iff
end Gruppen2048.Flat.V
