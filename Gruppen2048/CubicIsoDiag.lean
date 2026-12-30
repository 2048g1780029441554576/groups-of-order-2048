module

public import Gruppen2048.CubicIso
public import Gruppen2048.CubicCut
public import Gruppen2048.CubicDifference

/-! Ein Isomorphismus kann nach einer Korrektur des Schnitts in der
letzten Schicht rekonstruiert werden. Dafür genügen die Wirkung,
die Projektion des Faktorensystems und seine Diagonale. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Layers.Model

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] {d e h : ℕ}
    {L : Layers M e h} {K : Layers N e h} {B C : ActionData d e h}
    {t : Vec d → Vec d → M} {r : Vec d → Vec d → N}
    {u : L.Law B t} {v : K.Law C r} {s s' : Family d e}

variable (u : L.Law B t) (v : K.Law C r) (P : Vec d ≃ₗ[F] Vec d)
    (f : M ≃+ N) (w : Vec d → N)

theorem translates_iff_adjusted :
    Translates u v P f w ↔ ∀ x y, f (t x y) = K.adjusted C r P w x y := by
  unfold Translates adjusted
  simp only [eq_sub_iff_add_eq]

theorem adjusted_defect (hc : Intertwines u v P f)
    (hp : ∀ x y, K.proj (f (t x y)) = K.proj (K.adjusted C r P w x y)) (x y z : Vec d) :
    f (t x y) + f (t (x+y) z) - f (t x (y+z)) - f (t y z) =
    K.adjusted C r P w x y + K.adjusted C r P w (x+y) z -
      K.adjusted C r P w x (y+z) - K.adjusted C r P w y z := by
  rw [adjusted_law v,← hp,← hc,← u.cocycle,map_sub,map_sub,map_add]

theorem translates_corrected (h0 : w 0 = 0) (hc : Intertwines u v P f)
    (hp : ∀ x y, K.proj (f (t x y)) = K.proj (K.adjusted C r P w x y))
    (hd : ∀ x, f (t x x) = K.adjusted C r P w x x) :
    ∃ w' : Vec d → N, (∀ x, K.proj (w' x) = K.proj (w x)) ∧ w' 0 = 0 ∧
      Translates u v P f w' := by
  obtain ⟨l,hz,hl⟩ := K.correct_diagonal (fun x y => f (t x y)) (K.adjusted C r P w) hp
    (fun x => by rw [u.left,map_zero,adjusted_zero_left v P w h0])
    (fun x => by rw [u.right,map_zero,adjusted_zero_right v P w h0])
    (adjusted_defect u v P f w hc hp) hd
  refine ⟨fun x => w x + K.inc (l x),?_,?_,?_⟩
  · intro x
    rw [map_add,K.proj_inc,add_zero]
  · simp only [hz,h0,map_zero,zero_add]
  · intro x y
    dsimp only
    rw [map_add K.proj,K.proj_inc,add_zero,add_comm (w (x+y)),← add_assoc,hl]
    unfold adjusted
    abel

theorem iso_of_diagonal (h0 : w 0 = 0) (hc : Intertwines u v P f)
    (hp : ∀ x y, K.proj (f (t x y)) = K.proj (K.adjusted C r P w x y))
    (hd : ∀ x, f (t x x) = K.adjusted C r P w x x) : Nonempty (Model u ≃* Model v) := by
  obtain ⟨w',_,_,hw'⟩ := translates_corrected u v P f w h0 hc hp hd
  obtain ⟨a,_⟩ := iso_build u v P f w' hc hw'
  exact ⟨a⟩

end Gruppen2048.Binary.Third.Layers.Model
