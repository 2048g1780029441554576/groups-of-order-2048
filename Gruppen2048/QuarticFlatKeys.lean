module

public import Gruppen2048.QuarticFlatCorrespond

/-! The stratum associated to a pattern depends precisely on its linear isomorphism class. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Pattern

open Third Code

variable {d : ℕ} {a a' : Base d 3} {b : Pattern a} {b' : Pattern a'}
    {g : BasisChange d} {B : BasisChange 3} {j : a.Q → a.Q → F} {k : a'.Q → a'.Q → F}

noncomputable def key (b : Pattern a) : Strata d 3 :=
  stratum (sheet ⟨a,b.realize.choose,b.realize.choose_spec.1,b.realize.choose_spec.strong⟩)

theorem key_iff (b : Pattern a) (v : Sheets d 3) :
    b.key = stratum v ↔ ∃ j, ∃ hj : b.Realizes j, sheet ⟨a,j,hj.1,hj.strong⟩ = v := by
  rw [key,stratum_eq]
  constructor
  · rintro ⟨q,rfl⟩
    exact (point b.realize.choose_spec q).property
  intro hv
  obtain ⟨q,hq⟩ := point_onto rfl b.realize.choose_spec ⟨v,hv⟩
  exact ⟨q,congrArg Subtype.val hq⟩

theorem key_realizes (hj : b.Realizes j) :
    b.key = stratum (sheet ⟨a,j,hj.1,hj.strong⟩) := (key_iff b _).mpr ⟨_,hj,rfl⟩

theorem Correspond.pull (h : Correspond b b' g B) (hk : b'.Realizes k) :
    ∃ j, ∃ hj : b.Realizes j, Over ⟨a,j,hj.1,hj.strong⟩ ⟨a',k,hk.1,hk.strong⟩ g := by
  obtain ⟨P,hp,hm⟩ := lift_pair h.preserves
  have hc (x) : a'.c (P x) = a.c x := by rw [Base.c,hp,h.char]; rfl
  let j := fun x y => k (P x) (P y)
  have hj : b.Realizes j := by
    refine ⟨⟨fun x hx => ?_,fun x hx => ?_,fun x y z hx hy hz => ?_⟩,fun w => ?_,fun x hx => ?_⟩
    · dsimp only [j]; rw [map_one]; exact hk.1.1 _ ((hc x).trans hx)
    · dsimp only [j]; rw [map_one]; exact hk.1.2.1 _ ((hc x).trans hx)
    · dsimp only [j]; rw [map_mul,map_mul]
      exact hk.1.2.2 _ _ _ ((hc x).trans hx) ((hc y).trans hy) ((hc z).trans hz)
    · simp only [middleSquare,j,hm]
      exact (hk.2.1 _).trans (h.square _)
    · simp only [mix,skewBit,j,hm,h.axis]
      exact (hk.2.2 _ ((hc x).trans hx)).trans ((congrArg b'.n (hp x)).trans (h.mark _ hx))
  exact ⟨j,hj,P,0,hp,hc,rfl,fun x y _ _ => by simp [j]⟩

theorem key_eq : b.key = b'.key ↔ ∃ B, Correspond b b' 1 B := by
  obtain ⟨k,hk⟩ := b'.realize
  rw [key_realizes hk,key_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    exact necessary rfl hj hk (sheet_eq.mp h)
  rintro ⟨B,hB⟩
  obtain ⟨j,hj,he⟩ := hB.pull hk
  exact ⟨j,hj,sheet_eq.mpr he⟩

theorem key_hit (b : Pattern a) (g : BasisChange d) :
    b.key ∈ Set.range (fun u : FixedSheets g => stratum u.val) ↔ ∃ B, b.Stable g B := by
  rw [← fixed_iff_stable rfl]
  exact ⟨fun ⟨u,hu⟩ => ⟨⟨⟨u.val,(key_iff b _).mp hu.symm⟩,u.property⟩⟩,
    fun ⟨⟨v,hv⟩⟩ => ⟨⟨v.val,hv⟩,((key_iff b _).mpr v.property).symm⟩⟩

end Gruppen2048.Binary.Fourth.Flat.Base.Pattern
