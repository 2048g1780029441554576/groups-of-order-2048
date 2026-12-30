module
public import Gruppen2048.FlatVReach
public import Gruppen2048.FlatVFilter

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open LastPair ThirdSingle
variable {i : Index} {G : Type} [Group G]

def diff (s : Step i.N) := s.α i.Z * i.Z⁻¹

def rows (p : Triple i.N) := [p.r.q,p.s.q,p.t.q,p.d,p.e,p.f,diff p.r,diff p.s,diff p.t]

def Full (p : Triple i.N) :=
  (∃ k ∈ rows p, Index.mark k = true) ∧ (∃ k ∈ rows p, k.flag = true) ∧
  (∃ k ∈ rows p, Index.mark k ≠ k.flag)

structure Mild (s : Step i.N) : Prop where
  odd : ∀ a, Index.odd (s.α a) = Index.odd a
  phi : Quiet s.α i.phi (i.floor 2)
  floor : ∀ n : ℕ, 2 ≤ n → n < 6 → Quiet s.α (i.floor n) (i.floor (n+1))

structure Regular (p : Triple i.N) : Prop where
  r : Mild p.r
  s : Mild p.s
  t : Mild p.t
  phi : ∀ k ∈ rows p, k ∈ i.phi

structure Valid (p : Triple i.N) : Prop extends Regular p where
  full : Full p

theorem row_mem {p : Triple i.N} {j : i.N →* G} {x y z : G} (h : p.Fits j x y z) :
    ∀ a ∈ rows p, j a ∈ series G 1 := by
  intro a ha
  simp only [rows,List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [← h.one.sq,← sq];exact Binary.sq_mem _
  · rw [← h.two.sq,← sq];exact Binary.sq_mem _
  · rw [← h.three.sq,← sq];exact Binary.sq_mem _
  · rw [h.a];exact comm_mem _ _
  · rw [h.b];exact comm_mem _ _
  · rw [h.c];exact comm_mem _ _
  · rw [diff,← h.one.bracket];exact comm_mem _ _
  · rw [diff,← h.two.bracket];exact comm_mem _ _
  rw [diff,← h.three.bracket];exact comm_mem _ _

theorem Valid.reached {p : Triple i.N} (h : Valid p) {j : i.N →* G} {x y z : G}
    (c : p.Fits j x y z) : j i.b ∈ series G 1 ∧ j i.H ∈ series G 1 := by
  have hh (k) (hk : k ∈ rows p) := (origin j k (h.phi k hk)).mp (row_mem c k hk)
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩,⟨k,hk,hk'⟩⟩ := h.full
  have ha₁ := hh a ha
  have hb₁ := hh b hb
  have hk₁ := hh k hk
  rw [if_pos ha'] at ha₁
  rw [if_pos hb'] at hb₁
  have u : j i.b ∈ series G 1 ∨ j i.H ∈ series G 1 := by
    cases ea : Index.mark k <;> cases eb : k.flag <;> simp [ea,eb] at hk' hk₁
    · exact Or.inr hk₁
    exact Or.inl hk₁
  rcases u with h₁|h₂
  · exact ⟨h₁,(Subgroup.mul_mem_cancel_left _ (show (if Index.mark b then j i.b else 1)
      ∈ series G 1 from by split;exact h₁;exact one_mem _)).mp hb₁⟩
  exact ⟨(Subgroup.mul_mem_cancel_right _ (show (if a.flag then j i.H else 1)
      ∈ series G 1 from by split;exact h₂;exact one_mem _)).mp ha₁,h₂⟩

theorem phi_lower {j : i.N →* G} (hb : j i.b ∈ series G 1) (hh : j i.H ∈ series G 1) :
    i.phi.map j ≤ series G 1 := by
  rintro _ ⟨k,hk,rfl⟩
  apply (origin j k hk).mpr
  exact mul_mem (by split;exact hb;exact one_mem _) (by split;exact hh;exact one_mem _)

theorem floor_lower {j : i.N →* G} (hb : j i.b ∈ series G 1) (n) (hn : 2 ≤ n) (hl : n ≤ 6) :
    (i.floor n).map j ≤ series G n := by
  rintro _ ⟨k,hk,rfl⟩
  exact all_floor j hb n hn hl hk
end Gruppen2048.Flat.V
