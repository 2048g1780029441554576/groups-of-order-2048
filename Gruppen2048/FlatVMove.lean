module
public import Gruppen2048.FlatVAt

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {G D : Type} [Group G] [Group D] {u v : Param}

theorem mem_e (e : G ≃* D) (x : G) (n) :
    e x ∈ series D n ↔ x ∈ series G n := by
  rw [← series_map e.toMonoidHom e.surjective]
  exact ⟨by rintro ⟨k,hk,h⟩;rwa [← e.injective h],fun h => ⟨_,h,rfl⟩⟩

theorem point_scene (u : Param) : ∃ (f : Frame (GroupOf u) 6) (d : Rad f),
    f.w = baseB u ∧ f.z = baseZ u ∧ d.h = baseH u := by
  obtain ⟨f,d,_,b,z,h,_,_⟩ := (u.1.valid u.2).scene
  exact ⟨f,d,b,z,h⟩

def Prime (b : G) := b ∈ series G 1 ∧ b^2 ∉ series G 4

theorem prime (u : Param) : Prime (baseB u) := by
  obtain ⟨f,_,hb,_⟩ := point_scene u
  rw [← hb]
  exact ⟨f.hw,f.ns⟩

theorem Prime.map {b : G} (h : Prime b) (e : G ≃* D) : Prime (e b) :=
  ⟨(mem_e _ _ _).mpr h.1,by rw [← map_pow,mem_e];exact h.2⟩

theorem replaceB [Finite G] (hg : Shape G 4 3 2) (f : Frame G 6) (d : Rad f)
    {b : G} (hb : Prime b) : ∃ k : Param, At k b f.z d.h := by
  have hh := f.toAxes.square hb.1
  rw [bit_one.mpr hb.2] at hh
  have ha : f.toAxes.a b = 0 := by
    rcases casesF (f.toAxes.a b) with h|h
    · exact h
    rw [h,mul_one,twice] at hh
    exact (one_ne_zero hh).elim
  rw [ha,mul_zero,zero_add] at hh
  let f' : Frame G 6 := ⟨f.toTower,b,hb.1,ha,hh.symm⟩
  let d' : Rad f' := ⟨d.h,d.mem,d.non,d.a,d.hz⟩
  exact present hg f' d'

def HoldZH (u v : Param) :=
  ∃ e : GroupOf u ≃* GroupOf v, e (baseZ u) = baseZ v ∧ e (baseH u) = baseH v
def HoldB (u v : Param) :=
  ∃ e : GroupOf u ≃* GroupOf v, e (baseB u) = baseB v

theorem separate (u v : Param) : label u = label v ↔ ∃ k, HoldB u k ∧ HoldZH k v := by
  constructor
  · intro hh
    obtain ⟨e⟩ := (label_iff _ _).mp hh
    obtain ⟨f,d,_,hz,hd⟩ := point_scene v
    obtain ⟨k,g,hb,hz',hh'⟩ := replaceB (v.1.shape v.2) f d ((prime u).map e)
    refine ⟨k,⟨e.trans g.symm,?_⟩,⟨g,hz'.trans hz,hh'.trans hd⟩⟩
    exact g.symm_apply_eq.mpr hb.symm
  rintro ⟨k,⟨e,_⟩,⟨g,_⟩⟩
  exact (label_iff _ _).mpr ⟨e.trans g⟩

theorem distinct_by {A : Type} {f : Param → A}
    (b : ∀ u v, HoldB u v → f u = f v) (z : ∀ u v, HoldZH u v → f u = f v)
    (h : label u = label v) : f u = f v := by
  obtain ⟨k,h₁,h₂⟩ := (separate _ _).mp h
  exact (b _ _ h₁).trans (z _ _ h₂)

#print axioms separate
end Gruppen2048.Flat.V
