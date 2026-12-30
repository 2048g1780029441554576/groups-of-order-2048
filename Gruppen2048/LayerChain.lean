module

public import Gruppen2048.LayerSparse

/-! Zwei untere Rangschranken kontrollieren die Exaktheit an einer Stelle.
Bei zwei aufeinanderfolgenden Stellen werden sowohl die freien unteren
Vertreter als auch alle Restscherungen erfasst. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer

open Third Third.Pairing

variable {M N O : Type} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid O]
    [Module F M] [Module F N] [Module F O] {m n : ℕ}

theorem exact_at [Module.Finite F N] (f : M →ₗ[F] N) (g : N →ₗ[F] O)
    (hz : ∀ x, g (f x) = 0) (hf : m ≤ Module.finrank F (LinearMap.range f))
    (hg : n ≤ Module.finrank F (LinearMap.range g)) (hn : Module.finrank F N ≤ m+n) :
    LinearMap.range f = LinearMap.ker g := by
  let _ := Module.addCommMonoidToAddCommGroup F (M := N)
  let _ := Module.addCommMonoidToAddCommGroup F (M := O)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (hz x)
  · have := LinearMap.finrank_range_add_finrank_ker g
    omega

theorem rank_samples (f : M →ₗ[F] N) (g : N →ₗ[F] Vec n)
    (ws : List ℕ) (hb : ∀ w ∈ ws, w < 2 ^ n)
    (hi : ∀ i : Fin ws.length, ∃ u, g (f u) = unpack n (ws.get i))
    [Module.Finite F M] :
    bitRank ws ≤ Module.finrank F (LinearMap.range f) := by
  have he : Submodule.span F {v | v ∈ ws.map (unpack n)} ≤ LinearMap.range (g.comp f) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    exact hi i
  rw [bitRank_eq _ _ hb]
  apply (Submodule.finrank_mono he).trans
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

namespace Start

variable {d e h k s t l : ℕ} {A : Datum d e h} {r : Next A k}

def joint (r : Next A k) (v : Vec n →ₗ[F] X d e h k) :=
  v.coprod (shearMatrix r)

def padRest (w : Vec l →ₗ[F] Params d e h k) : Vec l →ₗ[F] Vec n × Params d e h k :=
  LinearMap.prod 0 w

structure BasisTest (r : Next A k) (v : Vec n →ₗ[F] X d e h k)
    (w : Vec l →ₗ[F] Params d e h k) (s t : ℕ) : Prop where
  lower : ∀ i, v i ∈ LinearMap.ker (equations r)
  rest : ∀ i, w i ∈ LinearMap.ker (shearMatrix r)
  rk_eq : t ≤ Module.finrank F (LinearMap.range (equations r))
  rk_joint : s+n ≤ Module.finrank F (LinearMap.range (joint r v))
  rk_rest : l ≤ Module.finrank F (LinearMap.range (padRest (n:=n) w))
  xdim : Module.finrank F (X d e h k) ≤ (s+n)+t
  pdim : Module.finrank F (Params d e h k) ≤ l+s

namespace BasisTest

variable {v : Vec n →ₗ[F] X d e h k} {w : Vec l →ₗ[F] Params d e h k}
    (b : BasisTest r v w s t) (o : Start r)

def lowerAt (b : BasisTest r v w s t) (i : Vec n) : Lower r := ⟨v i,b.lower i⟩
def restAt (b : BasisTest r v w s t) (i : Vec l) : Rest r := ⟨w i,b.rest i⟩

include b

theorem exact_lower : LinearMap.range (joint r v) = LinearMap.ker (equations r) := by
  letI : Finite (ActionData d e k) := Module.finite_of_finite F
  letI : Finite (Vec e →ₗ[F] Vec k) := Module.finite_of_finite F
  letI : Module.Finite F (X d e h k) := Module.Finite.of_finite
  refine exact_at (joint r v) (equations r) ?_ b.rk_joint b.rk_eq b.xdim
  rintro ⟨i,p⟩
  change equations r (v i + shearMatrix r p) = 0
  rw [map_add,LinearMap.mem_ker.mp (b.lower i),LinearMap.mem_ker.mp (shear_valid r p),zero_add]

theorem exact_rest : LinearMap.range (padRest (n:=n) w) = LinearMap.ker (joint r v) := by
  refine exact_at (padRest w) (joint r v) ?_ b.rk_rest b.rk_joint ?_
  swap
  · rw [Module.finrank_prod,Module.finrank_fin_fun]
    have := b.pdim
    omega
  · intro j
    change v 0 + shearMatrix r (w j) = 0
    rw [map_zero,LinearMap.mem_ker.mp (b.rest j),zero_add]

theorem rest_onto : Function.Surjective b.restAt := by
  rintro ⟨p,hp⟩
  have hh : ((0 : Vec n),p) ∈ LinearMap.ker (joint r v) := by
    rw [LinearMap.mem_ker]
    change v 0 + shearMatrix r p = 0
    rw [map_zero,LinearMap.mem_ker.mp hp,zero_add]
  rw [← b.exact_rest] at hh
  obtain ⟨i,hi⟩ := hh
  exact ⟨i,Subtype.ext (congrArg Prod.snd hi)⟩

theorem cells : Function.Bijective (fun i => o.indexOf (b.lowerAt i)) := by
  constructor
  · intro i j h
    obtain ⟨p,hp⟩ := (o.cell_iff_move _ _).mp (congrArg Subtype.val h)
    have he : v i = v j + shearMatrix r p := congrArg Subtype.val hp
    have hh : (j-i,p) ∈ LinearMap.ker (joint r v) := by
      rw [LinearMap.mem_ker]
      change v (j-i) + shearMatrix r p = 0
      rw [map_sub,he]
      abel
    rw [← b.exact_rest] at hh
    obtain ⟨q,hq⟩ := hh
    exact (sub_eq_zero.mp (show j-i = 0 from (congrArg Prod.fst hq).symm)).symm
  · rintro ⟨_,x,rfl⟩
    have hx : x.val ∈ LinearMap.range (joint r v) := (SetLike.ext_iff.mp b.exact_lower x.val).mpr x.property
    obtain ⟨⟨i,p⟩,hp⟩ := hx
    exact ⟨i,Subtype.ext ((o.cell_iff_move x (b.lowerAt i)).mpr ⟨p,Subtype.ext hp.symm⟩).symm⟩

#print axioms cells
#print axioms rest_onto

end BasisTest
end Start
end Gruppen2048.Binary.Fourth.Layer
