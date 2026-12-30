module
public import Gruppen2048.ShortMarkMove

/-! Rechnen auf den Wirkungsparametern mit Bildern der Erzeuger. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {s : Bool} {π : Q →* TopV} {xs : List Q} {rs : Code}

theorem aut_ext {f g : AddAut (V s)} (hx : f (xV s) = g (xV s))
    (hy : f (yV s) = g (yV s)) (hz : f (zV s) = g (zV s)) (a : V s) : f a = g a := by
  have he (t : ZMod 2) : f (lowV s t) = g (lowV s t) := by
    rcases bin t with rfl | rfl
    · simp
    · exact hz
  have hp (x : V s) (h : f x = g x) (t : ZMod 2) : f (partV x t) = g (partV x t) := by
    unfold partV; split <;> simp [h]
  rw [← mix_base a]
  simp only [mix,baseXY,map_add,he,hp _ hx,hp _ hy]

def coefficient (ns : List ℕ) (n : ℕ) (a : V s) (j : ℕ) : ZMod 2 :=
  let u := PC.word dirs (ns.getD j 0)
  chi n 3 u * X a + chi n 0 u * Y a

def next (t : Move s) (n : ℕ) : ℕ :=
  enc s (coefficient t.1 n t.2.1) (coefficient t.1 n t.2.2)

theorem low_fix {β : AddAut (V s)} (h : β (zV s) = zV s) (b : ZMod 2) :
    β (lowV s b) = lowV s b := by
  rcases bin b with rfl | rfl
  · simp
  · exact h

theorem actZ (n : ℕ) (x : Q) : action π s n x (zV s) = zV s := by
  rw [action_apply,show X (zV s) = 0 from rfl,show Y (zV s) = 0 from rfl]
  simp

theorem next_ok (hp : PC.Presents rs xs) (hπ : xs.map π = dirs) (h1 : series Q 1 = lastGens xs 3)
    {t : Move s} {g : Deck Q s} (ht : holds xs t g) (n : ℕ) :
    g • label π s n = label π s (next t n) := by
  have h : ∀ x a, g.2.symm (action π s (next t n) x a) =
      action π s n (g.1.symm x) (g.2.symm a) := by
    apply extend hp g.1.symm g.2.symm
    intro j hj a
    by_cases hk : j < 3
    · have he := enc_val s (coefficient t.1 n t.2.1) (coefficient t.1 n t.2.2) j hk
      obtain ⟨hx,hy⟩ := std_xy (s := s) hπ (next t n) j hj hk
      have hh := fixed_inv ht.2.1
      apply aut_ext (f := (action π s (next t n) xs[j]).trans g.2.symm)
        (g := g.2.symm.trans (action π s n (g.1.symm xs[j]))) _ _ _ a
      · simp only [AddEquiv.trans_apply,hx,map_add,low_fix hh]
        rw [action_apply,image_at ht hπ,next,he.1]
        unfold coefficient
        rw [← ht.2.2]; rfl
      · simp only [AddEquiv.trans_apply,hy,map_add,low_fix hh]
        rw [action_apply,image_at ht hπ,next,he.2]
        unfold coefficient
        rw [← ht.2.2]; rfl
      · simp only [AddEquiv.trans_apply,hh,actZ]
    · rw [late_at hπ s _ j hj (by omega),action_apply,late_image hπ h1 _ _ hj (by omega),chi_one,chi_one]
      simp
  rw [label_iff]
  intro x a
  apply g.2.symm.injective
  rw [h,MulEquiv.symm_apply_apply,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

def engine (s : Bool) {m : ℕ → ℕ → ℕ} (hm : Full.Rule rs xs m)
    (hp : PC.Presents rs xs) (hπ : xs.map π = dirs) (h1 : series Q 1 = lastGens xs 3) :
    Calc (Move s) (Deck Q s) (Label Q s) where
  mul := times m
  act := next
  rep := holds xs
  lab := label π s
  dom := Dom s
  inj := label_inj hπ
  rep_mul := times_ok hm
  rep_act h n _ := ⟨enc_dom _ _ _,next_ok hp hπ h1 h n⟩

#print axioms engine
end Gruppen2048.Fifth.ShortMark
