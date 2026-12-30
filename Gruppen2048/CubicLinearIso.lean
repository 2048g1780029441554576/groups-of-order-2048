module

public import Gruppen2048.CubicBasepoint
public import Gruppen2048.CubicChart
public import Gruppen2048.CubicMotion

/-! Die Hebbarkeit eines vorgegebenen Basiswechsels ist ein lineares
Gleichungssystem. Alle Abhängigkeiten von der vorab gewählten Hebung
stecken in einer einzigen quadratischen Abbildung. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

variable {P : Vec d ≃ₗ[F] Vec d} {Q : Vec e ≃ₗ[F] Vec e} {Z : Vec h ≃ₗ[F] Vec h}
    {f g : M ≃+ N} {l m : Vec d → Vec e}

def OffsetEq (_u : L.Law B t) (_v : K.Law C r) (P : Vec d ≃ₗ[F] Vec d)
    (f : M ≃+ N) (l : Vec d → Vec e) (p : Pair d → Vec h) : Prop :=
  ∀ x, f (t x x) =
    K.inc (diag p x) + (K.inc (K.square (l x) + C (P x) (l x)) + r (P x) (P x))

variable {p : Pair d → Vec h}

private theorem cancel_offset (K : Layers N e h) (z b c a : Vec h) (w : N) :
    K.inc z + (K.inc a + w) + K.inc b = K.inc (a+c) + w ↔ z+b = c := by
  rw [show K.inc z + (K.inc a + w) + K.inc b = K.inc (z+b) + (K.inc a + w)
        from by rw [map_add]; abel,
      show K.inc (a+c) + w = K.inc c + (K.inc a + w) from by rw [map_add]; abel,
      add_left_inj,K.inj.eq_iff]

theorem OffsetEq.diag_iff (ho : OffsetEq u v P f l p) (hu : Over u s)
    (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e)
    (hg : ∀ b, g b = f b + K.inc (U (L.proj b))) (hm : ∀ x, m x = l x + T x) (x : Vec d) :
    g (t x x) = K.inc (K.square (m x) + C (P x) (m x)) + r (P x) (P x) ↔
      diag p x + U (quad s x) = K.square (T x) + C (P x) (T x) := by
  rw [hg,hu,ho x,hm,map_add K.square,map_add (C (P x)),add_add_add_comm
    (K.square (l x)) (K.square (T x)),cancel_offset]
  rfl

theorem Comparison.witness_iff (a : Comparison u v s s' P Q Z f l)
    (hu : Over u s) (ho : OffsetEq u v P f l p) :
    (∃ g m, Witness u v s s' P Q Z g m) ↔
      ∃ (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e), ∀ x,
        diag p x + U (quad s x) = K.square (T x) + C (P x) (T x) := by
  constructor
  · rintro ⟨g,m,b⟩
    obtain ⟨U,hg⟩ := L.kernel_difference K Q Z f g a.inc_eq b.inc_eq a.proj_eq b.proj_eq
    obtain ⟨T,hm⟩ := a.shift_difference b.comparison
    exact ⟨U,T,fun x => (ho.diag_iff hu U T hg hm x).mp (b.diag_eq x)⟩
  · rintro ⟨U,T,h⟩
    obtain ⟨g,hi,hp,hg⟩ := L.kernel_variation K Q Z f a.inc_eq a.proj_eq U
    have b := a.vary T
    refine ⟨g,fun x => l x + T x,⟨a.toGraded,hi,hp,b.zero,b.cross_eq,?_⟩⟩
    intro x
    exact (ho.diag_iff (m := fun y => l y + T y) hu U T hg (fun _ => rfl) x).mpr (h x)

theorem graded_test (a : Graded u v s s' P Q Z) (hu : Over u s) (hv : Over v s') :
    ∃ p : Pair d → Vec h,
      ((∃ g m, Witness u v s s' P Q Z g m) ↔
        ∃ (U : Vec e →ₗ[F] Vec h) (T : Vec d →ₗ[F] Vec e), ∀ x,
          diag p x + U (quad s x) = K.square (T x) + C (P x) (T x)) := by
  obtain ⟨f,l,b⟩ := a.comparison
  obtain ⟨p,hp,_⟩ := b.offset hu hv
  exact ⟨p,b.witness_iff hu hp⟩

end Gruppen2048.Binary.Third.Layers.Model
