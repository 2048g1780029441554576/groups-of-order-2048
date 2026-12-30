module

public import Gruppen2048.QuarticFlatRotate

/-! A basis of the character kernel and an outer element give the required nonzero restriction. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Chart

open Third

variable {n : ℕ} {G : Type} [Group G] {a : Chart (n+1) G} {s : G}

structure Split (a : Chart (n+1) G) (s : G) extends Refined a s where
  E : Vec n →ₗ[F] Vec (n+1)
  einj : Function.Injective E
  ek : ∀ x, a.C (E x) = 0
  span : ∀ w, ∃ x, w = a.P (E x) ∨ w = a.P (E x) + a.P (a.X s)

theorem split_exists (a : Chart (n+1) G) : ∃ s : G, Nonempty (Split a s) := by
  obtain ⟨v,hv⟩ : ∃ v, a.C v = 1 := by
    by_contra! h
    exact a.nz (LinearMap.ext fun v => (scalar_cases _).resolve_right (h v))
  obtain ⟨s,hx,_⟩ := a.onto v 0
  have hs : a.C (a.X s) = 1 := hx.symm ▸ hv
  obtain ⟨l⟩ := refine_plane hs
  have hr : LinearMap.range a.C = ⊤ := LinearMap.range_eq_top.mpr fun t =>
    ⟨t • v,by rw [map_smul,hv,smul_eq_mul,mul_one]⟩
  have hd := a.C.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_self,Module.finrank_pi,Fintype.card_fin] at hd
  let e : Vec n ≃ₗ[F] LinearMap.ker a.C := LinearEquiv.ofFinrankEq _ _
    (by rw [Module.finrank_pi,Fintype.card_fin]; omega)
  let E := (LinearMap.ker a.C).subtype.comp e.toLinearMap
  have he (u) (hu : a.C u = 0) : ∃ x, E x = u := by
    obtain ⟨x,h⟩ := e.surjective ⟨u,hu⟩
    exact ⟨x,congrArg Subtype.val h⟩
  refine ⟨s,⟨⟨l,E,fun x y h => e.injective (Subtype.ext h),fun x => (e x).property,?_⟩⟩⟩
  intro w
  obtain ⟨u,rfl⟩ := a.surj w
  rcases scalar_cases (a.C u) with h|h
  · obtain ⟨x,rfl⟩ := he u h
    exact ⟨x,Or.inl rfl⟩
  obtain ⟨x,hx⟩ := he (u+a.X s) (by rw [map_add,h,hs,tensor_add_self])
  exact ⟨x,Or.inr (by rw [hx,map_add,add_assoc,twice,add_zero])⟩

namespace Split

variable (l : Split a s)

def p := a.P.comp l.E

theorem p_ne : l.p ≠ 0 := by
  intro he
  have hall (w) (hw : w ≠ (0 : Vec 2)) : w = a.P (a.X s) := by
    obtain ⟨x,hx|hx⟩ := l.span w
    · exact (hw (hx.trans (LinearMap.congr_fun he x))).elim
    rw [show a.P (l.E x) = 0 from LinearMap.congr_fun he x,zero_add] at hx
    exact hx
  have h := (hall ![1,0] (fun h => one_ne_zero (congrFun h 0))).trans
    (hall ![0,1] (fun h => one_ne_zero (congrFun h 1))).symm
  exact one_ne_zero (congrFun h 0)

def point (q : AllMaps n 1) : Point n := ⟨q,l.p,l.p_ne,l.r⟩

theorem spans (q : AllMaps n 1) : (l.point q).Spans (a.P (a.X s)) := l.span

end Gruppen2048.Binary.Fourth.Flat.Chart.Split
