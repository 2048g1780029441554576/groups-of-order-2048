module

public import Gruppen2048.PcSpaceFamily
public import Gruppen2048.PcSpaceGood
public import Gruppen2048.PcFrameCount

/-! Die Wirkung auf allen Masken einer zulässigen Basis ist mit dem
Wechsel der Präsentation der Elterngruppe verträglich. -/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

variable {e d k n : ℕ} {p bs vs ys zs : List ℕ} {rs : Code} {t : Code → ℕ → Bool}
  {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

def Carries (rs : Code) (bs : List ℕ) (T : Vec d →ₗ[F] Vec d) : Prop :=
  ∀ {H : Type} [Group H] {xs : List H}, Presents rs xs →
    ∃ ys : List H, Presents rs ys ∧ ∀ x : Vec d, LineChange rs xs ys (encode bs x) (encode bs (T x))

theorem Carries.id (rs : Code) (bs : List ℕ) : Carries (d := d) rs bs LinearMap.id := by
  intro H _ xs hp
  exact ⟨xs,hp,fun _ => LineChange.refl _ _ _⟩

theorem Carries.comp {T S : Vec d →ₗ[F] Vec d} (ht : Carries rs bs T) (hs : Carries rs bs S) :
    Carries rs bs (T.comp S) := by
  intro H _ xs hp
  obtain ⟨ys,hy,hxy⟩ := hs hp
  obtain ⟨zs,hz,hyz⟩ := ht hy
  exact ⟨zs,hz,fun x => LineChange.trans (hxy x) (hyz (S x))⟩

theorem Step.carries {g : List ℕ} {T : Vec d →ₗ[F] Vec d} (hs : Step rs bs g T) :
    Carries rs bs T := by
  intro H _ xs hp
  exact ⟨Mark.substW xs g,hs.2 hp⟩

theorem carries_of_path (h : Space.FamilyCert e n ms gens route)
    (hgen : ∀ g ∈ gens, Carries rs bs (bitMap (e+1) g))
    (a : Space.rightGroup (family (e+1) n ms)) : Carries rs bs a.val.toLinearMap := by
  obtain ⟨i,hi⟩ := Space.rightGroup_rep _ h.has_id a
  rw [hi]
  exact route_induct_comp h.len h.matrices h.genlen h.identity h.path
    (Carries rs bs) (Carries.id rs bs) (fun _ _ => Carries.comp) hgen i

theorem Carries.transport {U W : Space.Plane (e+1)} {a : BasisChange (e+1)}
    (ht : Carries rs bs a.toLinearMap) (hc : HoleChart e bs vs)
    (hu : ValidSpace k U) (hw : ValidSpace k W) (hy : RealizesSpace bs ys U)
    (hz : RealizesSpace bs zs W) (hyl : ys.length = k) (hzl : zs.length = k)
    (he : ∀ x, x ∈ U ↔ a x ∈ W) {G : Type} [Group G]
    (hb : HasBasis p k G (rs,ys)) : HasBasis p k G (rs,zs) := by
  obtain ⟨H,j,hh,φ,xs,hs,hk,hp,hl⟩ := hb
  obtain ⟨ws,hw',hmove⟩ := ht hp
  refine ⟨H,j,hh,φ,ws,hs,hk,hw',?_⟩
  intro v hv
  obtain ⟨y,hwy,hy0,hyv⟩ := (hz.lines hc hw hzl v).mp hv
  obtain ⟨x,rfl⟩ := a.surjective y
  have hx : x ≠ 0 := fun h => hy0 (by rw [h,map_zero])
  have hm := (hy.lines hc hu hyl (encode bs x)).mpr ⟨x,(he x).mpr hwy,hx,rfl⟩
  rw [← hyv]
  exact hmove x (hl _ hm)

end Gruppen2048.PC.Plane
