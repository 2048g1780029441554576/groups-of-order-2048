module

public import Gruppen2048.LayerLinear

/-! Explizite Wahl des Schnitts. Ein Wechsel des Kernschnitts wirkt
durch einen Korand, eine Verschiebung des Faktors durch Inflation. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third

variable {G H : Type} [Group G] [Group H] {d h k : ℕ}

namespace Chart

variable (D : Chart G H h) (ν : H → Vec d) (T : Vec h →ₗ[F] Vec k)
    (C : ActionData d h k) (t : H → H → Third.Carrier T)

def sectionZ (x : G) := carrierPair T (D.z x) 0

def pack (x y : G) : Vec k :=
  carrierFibre (t (D.π x) (D.π y) + carrierInc T (C (ν (D.π x)) (D.z y))
    + D.sectionZ T y + D.sectionZ T x - D.sectionZ T (x*y))

theorem section_proj (x : G) : carrierProj T (D.sectionZ T x) = D.z x := rfl

variable {D ν T C t} {ω : H → H → H → Vec k}

theorem Output.core_pack (ht : D.Output ν T C ω t) (x y : G) :
    D.core ν T C (D.pack ν T C t) (D.sectionZ T) x y = t (D.π x) (D.π y) := by
  let v := t (D.π x) (D.π y) + carrierInc T (C (ν (D.π x)) (D.z y))
    + D.sectionZ T y + D.sectionZ T x - D.sectionZ T (x*y)
  have he : carrierInc T (D.pack ν T C t x y) = v := by
    apply carrier_ext
    · change 0 = carrierProj T v
      have hi : ∀ z, carrierProj T (carrierInc T z) = 0 := (standardLayers T).proj_inc
      unfold v
      rw [map_sub,map_add,map_add,map_add,ht.proj,hi,D.section_proj,D.section_proj,
        D.section_proj,D.z_mul]
      abel
    · rfl
  rw [core,he]
  unfold v
  abel

theorem Output.packed (ht : D.Output ν T C ω t)
    (hν : ∀ x y, ν (x*y) = ν x + ν y) (h1 : ν 1 = 0) :
    D.Input ν T C ω (D.pack ν T C t) :=
  ht.input hν h1 (by unfold sectionZ; rw [D.z_one]; rfl) (D.section_proj T) ht.core_pack

theorem pack_add (D : Chart G H h) (ν : H → Vec d) (T : Vec h →ₗ[F] Vec k)
    (C : ActionData d h k) (t : H → H → Third.Carrier T) (b : H → H → Vec k) (x y : G) :
    D.pack ν T C (fun a z => t a z + carrierInc T (b a z)) x y =
      D.pack ν T C t x y + b (D.π x) (D.π y) := by
  unfold pack
  rw [show t (D.π x) (D.π y) + carrierInc T (b (D.π x) (D.π y)) +
      carrierInc T (C (ν (D.π x)) (D.z y)) + D.sectionZ T y + D.sectionZ T x -
      D.sectionZ T (x*y) =
    (t (D.π x) (D.π y) + carrierInc T (C (ν (D.π x)) (D.z y)) +
      D.sectionZ T y + D.sectionZ T x - D.sectionZ T (x*y)) + carrierInc T (b (D.π x) (D.π y))
    by abel,carrierFibre_add,carrierInc_apply T (b _ _),carrierBase_pair,carrierTwist_zero_right,add_zero]
  rfl

theorem Input.packed {c : G → G → Vec k} (hc : D.Input ν T C ω c) (ho : Reduced ω)
    (hν : ∀ x y, ν (x*y) = ν x + ν y) (h1 : ν 1 = 0) :
    ∃ t, D.Output ν T C ω t ∧ Exact (fun x y => c x y - D.pack ν T C t x y) := by
  obtain ⟨t,u,ht,_,hu,he⟩ := hc.lower ho hν h1
  exact ⟨t,ht,same_core (D := D) (ν := ν) (C := C) (u := u) (u' := D.sectionZ T)
    hu (fun x y => (he x y).trans (ht.core_pack x y).symm)⟩

end Chart

theorem exact_chain {c c' c'' : G → G → Vec k}
    (h : Exact (fun x y => c x y - c' x y)) (h' : Exact (fun x y => c' x y - c'' x y)) :
    Exact (fun x y => c x y - c'' x y) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨a,ha⟩ := h'
  refine ⟨b+a,fun x y => ?_⟩
  refine Eq.trans ?_ ((congrArg₂ (· + ·) (hb x y) (ha x y)).trans (zero_add _))
  simp only [adjust,Pi.add_apply]
  abel

theorem exact_pull (π : G →* H) {c : H → H → Vec k} (h : Exact c) :
    Exact (fun x y => c (π x) (π y)) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨fun x => b (π x),fun x y => by rw [adjust,map_mul]; exact hb _ _⟩

end Gruppen2048.Binary.Fourth.Layer
