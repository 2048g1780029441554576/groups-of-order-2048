module
public import Gruppen2048.ShortMarkPack

/-! Wirkung des direkten Produkts auf dem Raum der Modulstrukturen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {s : Bool} {π : Q →* TopV} {xs : List Q} {rs : Code}

abbrev Deck (Q : Type) [Group Q] (s : Bool) := (Q ≃* Q) × AddAut (V s)
abbrev Move (s : Bool) := List ℕ × XY s

structure Label (Q : Type) (s : Bool) where
  ev : Q → V s → V s

instance : MulAction (Deck Q s) (Label Q s) where
  smul g l := ⟨fun x a => g.2 (l.ev (g.1.symm x) (g.2.symm a))⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def label (π : Q →* TopV) (s : Bool) (n : ℕ) : Label Q s :=
  ⟨fun x a => action π s n x a⟩

theorem label_inj (hπ : xs.map π = dirs) (m n : ℕ) (hm : Dom s m) (hn : Dom s n)
    (he : label π s m = label π s n) : m = n := by
  apply action_inj hπ m n hm hn
  apply MonoidHom.ext
  intro x
  apply AddEquiv.ext
  exact congrArg (fun l => l.ev x) he |> congrFun

theorem label_iff (g : Deck Q s) (i j : ℕ) :
    g • label π s i = label π s j ↔
      ∀ x a, g.2 (action π s i x a) = action π s j (g.1 x) (g.2 a) := by
  constructor
  · intro h x a
    have H := congrArg (fun l => l.ev (g.1 x) (g.2 a)) h
    change g.2 (action π s i (g.1.symm (g.1 x)) (g.2.symm (g.2 a))) = _ at H
    rw [MulEquiv.symm_apply_apply,AddEquiv.symm_apply_apply] at H
    exact H
  · intro h
    apply congrArg Label.mk
    funext x a
    change g.2 (action π s i (g.1.symm x) (g.2.symm a)) = action π s j x a
    rw [h,MulEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

def holds (xs : List Q) (t : Move s) (g : Deck Q s) : Prop :=
  Full.Im xs t.1 g.1 ∧ g.2 (zV s) = zV s ∧ pic g.2.symm = t.2

def times (m : ℕ → ℕ → ℕ) (t u : Move s) : Move s :=
  (Full.mulE m t.1 u.1,mix u.2 t.2.1,mix u.2 t.2.2)

theorem times_ok {m : ℕ → ℕ → ℕ} (hm : Full.Rule rs xs m) {t u : Move s} {g h : Deck Q s}
    (ht : holds xs t g) (hu : holds xs u h) : holds xs (times m t u) (g*h) := by
  refine ⟨ht.1.mul hm hu.1,?_,?_⟩
  · change g.2 (h.2 (zV s)) = _
    rw [hu.2.1,ht.2.1]
  · change _ = (mix u.2 t.2.1,mix u.2 t.2.2)
    rw [← hu.2.2,← ht.2.2,mix_pic (fixed_inv hu.2.1),mix_pic (fixed_inv hu.2.1)]
    rfl

theorem image_at {t : Move s} {g : Deck Q s} (ht : holds xs t g)
    (hπ : xs.map π = dirs) (j : ℕ) (hj : j < xs.length) :
    π (g.1.symm xs[j]) = PC.word dirs (t.1.getD j 0) := by
  have he := ht.1
  unfold Full.Im at he
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  have hk : j < t.1.length := hl ▸ hj
  have he' := congrArg (fun l => l[j]?) he
  simp [hj,hk] at he'
  rw [he',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some,← hπ,PC.word_map]

theorem late_image (hπ : xs.map π = dirs) (h1 : series Q 1 = lastGens xs 3)
    (α : Q ≃* Q) (j : ℕ) (hj : j < xs.length) (hk : 3 ≤ j) :
    π (α xs[j]) = 1 := by
  have hm : xs[j] ∈ series Q 1 := by
    rw [h1,lastGens]
    apply Subgroup.subset_closure
    change xs[j] ∈ xs.drop 3
    rw [List.mem_drop_iff_getElem]
    refine ⟨j-3,by omega,?_⟩
    simp only [Nat.add_sub_of_le hk]
  have hα : α xs[j] ∈ series Q 1 := by
    rw [← series_iso α 1]
    exact ⟨_,hm,rfl⟩
  have hs : series Q 1 ≤ π.ker := by
    rw [h1,lastGens]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have hh := List.mem_map_of_mem (f := π) (show x ∈ xs.drop 3 from hx)
    rw [List.map_drop,hπ] at hh
    simpa [dirs] using hh
  exact hs hα

#print axioms times_ok
#print axioms late_image
end Gruppen2048.Fifth.ShortMark
