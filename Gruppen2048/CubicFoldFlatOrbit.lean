module

public import Gruppen2048.CubicFoldFlatType
public import Gruppen2048.CubicFoldFlatMove
public import Gruppen2048.CubicFoldFlatSum

/-! Die Dimension und zwei Eigenschaften genügen, um einen Träger
bis auf Basiswechsel zu bestimmen. In der gemischten Lage muss neben
dem Unterraum der Höhe null ein weiterer Vektor abgebildet werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold.Flat

variable {d e : ℕ} {L K : Submodule F (Target d)}

theorem map_of_iff (P : First d)
    (h : ∀ p : Target d, p ∈ L ↔ pullPair P p ∈ K) :
    L.map (pullPair P) = K := by
  apply le_antisymm
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Submodule.mem_map.mp hp
    exact (h q).mp hq
  · rintro ⟨l,c⟩ hp
    obtain ⟨m,hm⟩ := pullPair_form_exists P l
    have hu : pullPair P (m,c) = (l,c) := Prod.ext hm rfl
    exact Submodule.mem_map.mpr ⟨(m,c),(h _).mpr (hu.symm ▸ hp),hu⟩

theorem mem_raised_iff {x : Covec d} (hx : ((x, 1) : Target d) ∈ L) (p : Target d) :
    p ∈ L ↔ p.1 - p.2 • x ∈ base L := by
  refine ⟨lower_mem L hx,fun hp => ?_⟩
  have ht := lift_mem L hx hp p.2
  rw [sub_add_cancel] at ht
  exact ht

theorem outside {x : Covec d} (hx : ((x, 1) : Target d) ∈ L) (h : ¬ splitOff L) :
    x ∉ base L := by
  intro hm
  have ht := L.sub_mem hx ((mem_base L x).mp hm)
  have he : ((x,1) : Target d) - (x,0) = (0,1) := Prod.ext (sub_self _) (sub_zero _)
  rw [he] at ht
  exact h ht

theorem same_orbit (hr : Module.finrank F L = Module.finrank F K)
    (hf : flat L ↔ flat K) (hs : splitOff L ↔ splitOff K) :
    ∃ P : First d, L.map (pullPair P) = K := by
  by_cases h : flat L
  · have h' := hf.mp h
    obtain ⟨P,hP⟩ := aligned_plain ((dim_flat L h).symm.trans (hr.trans (dim_flat K h')))
    refine ⟨P,map_of_iff P fun p => ?_⟩
    rw [← flatLift_base L h,← flatLift_base K h',mem_flatLift,mem_flatLift]
    exact and_congr (hP p.1) Iff.rfl
  have h' := mt hf.mpr h
  have hb := Nat.add_right_cancel ((dim_raised L h).symm.trans (hr.trans (dim_raised K h')))
  by_cases t : splitOff L
  · obtain ⟨P,hP⟩ := aligned_plain hb
    refine ⟨P,map_of_iff P fun p => ?_⟩
    rw [← splitLift_base L t,← splitLift_base K (hs.mp t),mem_splitLift,mem_splitLift]
    exact hP p.1
  obtain ⟨x,hx⟩ := exists_top L h
  obtain ⟨y,hy⟩ := exists_top K h'
  obtain ⟨P,hP,he⟩ := aligned hb (outside hx t) (outside hy (mt hs.mpr t))
  refine ⟨P,map_of_iff P fun p => ?_⟩
  rw [mem_raised_iff hx,mem_raised_iff hy,hP]
  have hm : pullForm P (p.1 - p.2 • x) = pullForm P p.1 - p.2 • y := by
    rw [← he]
    exact LinearMap.ext (fun v => rfl)
  rw [hm]
  rfl

theorem fixed_value (he : e ≤ 6) (h0 : 0 < Module.finrank F L)
    (hle : Module.finrank F L ≤ e) (hr : Module.finrank F L = Module.finrank F K)
    (hf : flat L ↔ flat K) (hs : splitOff L ↔ splitOff K) :
    highPart (1 : First d) e L = highPart (1 : First d) e K := by
  obtain ⟨P,hP⟩ := same_orbit hr hf hs
  have hl : L ≠ ⊥ := fun h => h0.ne' (Submodule.finrank_eq_zero.mpr h)
  have hk : K ≠ ⊥ := fun h => h0.ne' (hr.trans (Submodule.finrank_eq_zero.mpr h))
  exact highPart_motion 1 ((one_mul P).trans (mul_one P).symm) he
    ⟨L,hl,hle,stable_one L⟩ ⟨K,hk,hr.ge.trans hle,stable_one K⟩ hP

end Gruppen2048.Binary.Third.Pairing.Fold.Flat
