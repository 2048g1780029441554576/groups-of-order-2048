module

public import Gruppen2048.QuarticFlatShear
public import Gruppen2048.QuarticFlatMassAll

/-! Replace the scalar cochain in the isomorphism test by a splitting on the middle and a square identity. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Code

open Third Base

variable {d e : ℕ} {x y : Code d e} {g : BasisChange d}

def difference (x y : Code d e) (P : x.a.Q ≃* y.a.Q) (u v : x.a.Q) :=
  x.j u v - y.j (P u) (P v)

theorem diff_law {P : x.a.Q ≃* y.a.Q} (hc : ∀ u, y.a.c (P u) = x.a.c u) :
    x.a.Law (difference x y P) := by
  apply x.law.sub
  refine ⟨fun u hu => ?_,fun u hu => ?_,fun u v w hu hv hw => ?_⟩
  · dsimp only; rw [map_one]; exact y.law.1 _ ((hc u).trans hu)
  · dsimp only; rw [map_one]; exact y.law.2.1 _ ((hc u).trans hu)
  · dsimp only; rw [map_mul,map_mul]
    exact y.law.2.2 _ _ _ ((hc u).trans hu) ((hc v).trans hv) ((hc w).trans hw)

theorem compare_iff :
    Over x y g ↔ ∃ P : x.a.Q ≃* y.a.Q, Above P g ∧ (∀ u, y.a.c (P u) = x.a.c u) ∧
      x.a.Boundary (difference x y P) := by
  constructor
  · rintro ⟨P,f,hp,hc,h0,he⟩
    refine ⟨P,hp,hc,f,h0,fun u v hu hv => ?_⟩
    unfold difference coboundary
    linear_combination he u v hu hv
  rintro ⟨P,hp,hc,f,h0,he⟩
  refine ⟨P,f,hp,hc,h0,fun u v hu hv => ?_⟩
  have hh := he u v hu hv
  unfold difference coboundary at hh
  linear_combination hh

variable {P : x.a.Q ≃* y.a.Q} (hp : Above P g) (hc : ∀ u, y.a.c (P u) = x.a.c u)

theorem aligned (T : Vec d →ₗ[F] Vec e) (l : Vec e → F) :
    x.a.SplitOn (difference x y ((x.a.shear T).trans P)) l ↔
      x.a.SplitOn (difference x y P) l := by
  simp only [SplitOn,difference,MulEquiv.trans_apply,shear_tap]

include hp hc in
theorem over_square :
    Over x y g ↔ ∃ (T : Vec d →ₗ[F] Vec e) (l : Vec e → F),
      x.a.SplitOn (difference x y P) l ∧
      ∀ u, x.a.c u = 0 →
        x.j u u - y.j (P (x.a.shear T u)) (P (x.a.shear T u)) = l (quad x.a.S u.2) := by
  rw [compare_iff]
  constructor
  · rintro ⟨Q,hq,hc',h⟩
    obtain ⟨T,rfl⟩ := lifts hp hq
    obtain ⟨l,hl,he⟩ := (boundary_iff (diff_law hc')).mp h
    exact ⟨T,l,(aligned T l).mp hl,he⟩
  rintro ⟨T,l,hl,he⟩
  have hc' (u) : y.a.c (((x.a.shear T).trans P) u) = x.a.c u := hc _
  exact ⟨_,fun u => hp (x.a.shear T u),hc',(boundary_iff (diff_law hc')).mpr
    ⟨l,(aligned T l).mpr hl,he⟩⟩

include hp hc in
theorem over_linear {l : Vec e → F} (hl : x.a.SplitOn (difference x y P) l) :
    Over x y g ↔ ∃ (T : Vec d →ₗ[F] Vec e) (L : Covec e), ∀ u, x.a.c u = 0 →
      x.j u u - y.j (P (x.a.shear T u)) (P (x.a.shear T u)) =
        l (quad x.a.S u.2) + L (quad x.a.S u.2) := by
  rw [over_square hp hc]
  constructor
  · rintro ⟨T,k,hk,he⟩
    obtain ⟨L,hL⟩ := split_unique hl hk
    exact ⟨T,L,fun u hu => (he u hu).trans (hL _)⟩
  rintro ⟨T,L,hT⟩
  refine ⟨T,fun v => l v + L v,⟨by simp [hl.1],fun v w => ?_⟩,hT⟩
  dsimp only
  rw [map_add,← add_assoc,hl.2,add_add_add_comm]

end Gruppen2048.Binary.Fourth.Flat.Code
