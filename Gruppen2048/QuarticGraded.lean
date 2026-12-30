module

public import Gruppen2048.QuarticComplete
public import Gruppen2048.CubicGraded

/-! Isomorphisms in four layers. The map on the cubic quotient retains
the full correction of its section, which also enters the top equation. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth

open Third Third.Layers Third.Layers.Model FactorModel

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h k : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}
    {f : Layers.Model u → Layers.Model u → V k} {g : Layers.Model v → Layers.Model v → V k}

def change (u : L.Law B t) (v : K.Law C r) (P : Vec d ≃ₗ[F] Vec d)
    (a : M ≃+ N) (w : Vec d → N) (x : Layers.Model u) : Layers.Model v :=
  of v (P x.val.1,a x.val.2 + w x.val.1)

structure Graded (f : Layers.Model u → Layers.Model u → V k)
    (g : Layers.Model v → Layers.Model v → V k) (s s' : Family d e)
    (P : Vec d ≃ₗ[F] Vec d) (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h)
    (U : V k ≃* V k) (a : M ≃+ N) (w : Vec d → N) (b : Layers.Model u → V k) : Prop where
  lower : Witness u v s s' P Q Z a (fun x => K.proj (w x))
  translates : Translates u v P a w
  top : ∀ x y, U (f x y) * b (x*y) =
    b x * b y * g (change u v P a w x) (change u v P a w y)

theorem iso_iff_graded [Finite M] [Finite N] (hu : Over u s) (hv : Over v s')
    (hB : Full L.square B) (hC : Full K.square C)
    (hf : IsNormalizedCocycle f) (hg : IsNormalizedCocycle g)
    (ht : FullTop f) (ht' : FullTop g) :
    Nonempty (Cover hf ≃* Cover hg) ↔ ∃ P Q Z U a w b, Graded f g s s' P Q Z U a w b := by
  rw [extension_iso_iff_cochain (kernel_eq hf hu hB ht) (kernel_eq hg hv hC ht')]
  constructor
  · rintro ⟨U,i,b,hb⟩
    obtain ⟨a,ha⟩ := iso_kernel hu hv hB hC i
    obtain ⟨Z,hZ⟩ := iso_last hu hv hB hC i a ha
    obtain ⟨P,w,hi⟩ := iso_point i a ha
    have hc := iso_action i P a w ha hi
    have hr := iso_factor i P a w hi
    obtain ⟨Q,hQ⟩ := witness_of_coordinates hu hv hZ (iso_zero i P a w hi) hc hr
    refine ⟨P,Q,Z,U,a,w,b,⟨hQ,hr,?_⟩⟩
    intro x y
    rw [← show i x = change u v P a w x from val_injective (hi x),
      ← show i y = change u v P a w y from val_injective (hi y),hb]
  · rintro ⟨P,Q,Z,U,a,w,b,H⟩
    obtain ⟨i,hi⟩ := iso_build u v P a w H.lower.intertwines H.translates
    refine ⟨U,i,b,fun x y => ?_⟩
    rw [show i x = change u v P a w x from val_injective (hi x),
      show i y = change u v P a w y from val_injective (hi y),H.top]

namespace Label

def Related (p q : Fourth.Label d e h k) : Prop :=
  ∃ P Q Z U a w b, Fourth.Graded p.2.val q.2.val p.1.1.s q.1.1.s P Q Z U a w b

theorem iso_iff (p q : Fourth.Label d e h k) :
    Nonempty (GroupOf p ≃* GroupOf q) ↔ Related p q :=
  iso_iff_graded (p.1.1.over p.1.2) (q.1.1.over q.1.2) p.1.1.full q.1.1.full
    p.2.property.1 q.2.property.1 p.2.property.2 q.2.property.2

def rel (d e h k : ℕ) : Setoid (Fourth.Label d e h k) where
  r := Related
  iseqv := {
    refl := fun p => (iso_iff p p).mp ⟨MulEquiv.refl _⟩
    symm := fun {p q} hp => (iso_iff q p).mp ⟨((iso_iff p q).mpr hp).some.symm⟩
    trans := fun {p q r} hp hq => (iso_iff p r).mp
      ⟨((iso_iff p q).mpr hp).some.trans ((iso_iff q r).mpr hq).some⟩ }

abbrev Types (d e h k : ℕ) := Quotient (rel d e h k)

end Label

end Gruppen2048.Binary.Fourth
