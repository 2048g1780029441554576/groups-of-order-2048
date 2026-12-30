module

public import Gruppen2048.CubicFiber
public import Gruppen2048.CubicCrossChange
public import Gruppen2048.CubicTransport

/-! Jeder mit den drei Grunddaten verträgliche Basiswechsel erlaubt die
Wahl von Vergleichsabbildungen. Die noch fehlende Gleichheit der Quadrate
wird anschließend getrennt behandelt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

variable {P : Vec d ≃ₗ[F] Vec d} {Q : Vec e ≃ₗ[F] Vec e} {Z : Vec h ≃ₗ[F] Vec h}
    {f g : M ≃+ N} {l m : Vec d → Vec e}

structure Comparison (u : L.Law B t) (v : K.Law C r) (s s' : Family d e)
    (P : Vec d ≃ₗ[F] Vec d) (Q : Vec e ≃ₗ[F] Vec e) (Z : Vec h ≃ₗ[F] Vec h)
    (f : M ≃+ N) (l : Vec d → Vec e) : Prop extends Graded u v s s' P Q Z where
  inc_eq : ∀ z, f (L.inc z) = K.inc (Z z)
  proj_eq : ∀ b, K.proj (f b) = Q (L.proj b)
  zero : l 0 = 0
  cross_eq : ∀ x y, Q (cross s x y) + l (x+y) = l x + l y + cross s' (P x) (P y)

theorem Witness.comparison (a : Witness u v s s' P Q Z f l) :
    Comparison u v s s' P Q Z f l :=
  ⟨a.toGraded,a.inc_eq,a.proj_eq,a.zero,a.cross_eq⟩

theorem Graded.comparison (a : Graded u v s s' P Q Z) :
    ∃ f l, Comparison u v s s' P Q Z f l := by
  obtain ⟨f,hi,hp⟩ := L.transport_kernel K Q Z a.square_eq
  obtain ⟨l,h0,hl⟩ := cross_change s s' P Q a.quad_eq
  exact ⟨f,l,⟨a,hi,hp,h0,hl⟩⟩

theorem Comparison.intertwines (a : Comparison u v s s' P Q Z f l) :
    Intertwines u v P f := by
  intro x b
  rw [a.inc_eq,a.proj_eq,a.action_eq]

theorem Comparison.shift_difference (a : Comparison u v s s' P Q Z f l)
    (b : Comparison u v s s' P Q Z g m) :
    ∃ T : Vec d →ₗ[F] Vec e, ∀ x, m x = l x + T x := by
  have ha : ∀ x y, m (x+y) - l (x+y) = (m x - l x) + (m y - l y) := by
    intro x y
    have hh := congrArg₂ (· - ·) (b.cross_eq x y) (a.cross_eq x y)
    rw [add_sub_add_left_eq_sub,add_sub_add_right_eq_sub] at hh
    rw [hh]
    abel
  obtain ⟨T,hT⟩ := linear_of_additive (fun x => m x - l x) ha
  exact ⟨T,fun x => by rw [hT]; abel⟩

theorem Comparison.vary (a : Comparison u v s s' P Q Z f l) (T : Vec d →ₗ[F] Vec e) :
    Comparison u v s s' P Q Z f (fun x => l x + T x) := by
  refine ⟨a.toGraded,a.inc_eq,a.proj_eq,by simp [a.zero],?_⟩
  intro x y
  rw [← add_assoc,a.cross_eq,map_add]
  abel

theorem Comparison.proj_adjusted_eq (a : Comparison u v s s' P Q Z f l)
    (hu : Over u s) (hv : Over v s') {w : Vec d → N} (hw : ∀ x, K.proj (w x) = l x)
    (x y : Vec d) : K.proj (f (t x y)) = K.proj (K.adjusted C r P w x y) := by
  rw [a.proj_eq,hu,proj_adjusted,hw,hw,hw,hv,eq_sub_iff_add_eq]
  exact a.cross_eq x y

/-- Die Abweichung auf den Quadraten ist eine quadratische Abbildung. -/
theorem Comparison.offset (a : Comparison u v s s' P Q Z f l)
    (hu : Over u s) (hv : Over v s') :
    ∃! p : Pair d → Vec h, ∀ x, f (t x x) =
      K.inc (diag p x) + (K.inc (K.square (l x) + C (P x) (l x)) + r (P x) (P x)) := by
  obtain ⟨w,h0,hw⟩ := normalized_lift K l a.zero
  have hp := a.proj_adjusted_eq hu hv hw
  obtain ⟨c,hc,hl,_,ha⟩ := K.difference (fun x y => f (t x y)) (K.adjusted C r P w) hp
    (fun x => by rw [u.left,map_zero,adjusted_zero_left v P w h0])
    (fun x => by rw [u.right,map_zero,adjusted_zero_right v P w h0])
    (adjusted_defect u v P f w a.intertwines hp)
  obtain ⟨p,hd,he⟩ := pair_columns c ha hl
  have hh (x : Vec d) := hc x x
  simp only [adjusted_diag K C r P w h0,hw] at hh
  refine ⟨p,?_,?_⟩
  · intro x
    rw [hd,hh,sub_add_cancel]
  · intro b hb
    apply he
    intro x
    apply K.inj
    rw [hh,hb,add_sub_cancel_right]

end Gruppen2048.Binary.Third.Layers.Model
