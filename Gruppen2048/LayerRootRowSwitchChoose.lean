module

public import Gruppen2048.LayerRootRowSwitchWord

/-! A stable row of a realizable frame always admits the word data. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold

namespace Space

open Third Third.Pairing Third.Wide Start
open scoped Classical

attribute [local instance] Start.lowerGroup Start.restGroup
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 1500000

variable {a : Frame 3 4 3 1} {P : First 3} {w : ℕ}

theorem projection (B : Submodule F (Pair 3 → Vec 1)) :
    ∃ n, ∃ π : (Pair 3 → Vec 1) →ₗ[F] Vec n, Function.Surjective π ∧ LinearMap.ker π = B := by
  let n := Module.finrank F ((Pair 3 → Vec 1) ⧸ B)
  let e := LinearEquiv.ofFinrankEq (R := F) ((Pair 3 → Vec 1) ⧸ B) (Vec n)
    (by rw [Module.finrank_fin_fun])
  refine ⟨n,e.toLinearMap.comp B.mkQ,e.surjective.comp B.mkQ_surjective,?_⟩
  rw [LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr e.injective,Submodule.comap_bot,
    Submodule.ker_mkQ]

theorem Word.exists_of_start (o : Start a.2) (hp : P ∈ stab a)
    (bits : Params 3 4 3 1 → Vec w) : ∃ q : Word a P w, q.model = a ∧ q.bits = bits := by
  let p : Sym a.2 := ⟨P,hp⟩
  obtain ⟨U,hu⟩ := onTop_exists p
  obtain ⟨n,π,hπ,hk⟩ := projection (J a.1.s 1 a.2.T a.2.C ⊔ LinearMap.range (deltaTop P U))
  have hs (x : Lower a.2) : ∃ y z, p • o.classOf (x,0) = o.classOf (y,z) := by
    obtain ⟨⟨y,z⟩,h⟩ := o.class_onto (p • o.classOf (x,0))
    exact ⟨y,z,h.symm⟩
  choose y z hy using hs
  have ht (x : Lower a.2) (t : Params 3 4 3 1) :
      ∃ b, lowerMap a.2 t = y x - x → o.Rebase (y x) x t (b-z x) := by
    by_cases h : lowerMap a.2 t = y x - x
    · obtain ⟨v,hv⟩ := Rebase.exists_of_move o h
      exact ⟨v+z x,fun _ => by rwa [add_sub_cancel_right]⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose b hb using ht
  have hm (x : Lower a.2) : ∃ t, Step (o.raw (x,t)).val
      (o.raw (y x,z x + topLinear P U t)).val P := by
    refine ⟨0,?_⟩
    rw [map_zero,add_zero]
    exact (smul_iff p _ _).mp (hy x)
  exact ⟨⟨a,Link.refl a,o,hp,U,hu,n,π,hπ,hk,y,z,b,hm,hb,bits⟩,rfl,rfl⟩

#print axioms projection
#print axioms Word.exists_of_start

end Space

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold
