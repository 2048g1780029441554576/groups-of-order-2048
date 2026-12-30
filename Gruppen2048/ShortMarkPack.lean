module
public import Gruppen2048.ShortMarkMix

/-! Packen und Lesen der sechs Wirkungsbits. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
def Dom (s : Bool) (n : ℕ) := n < 128 ∧ n.testBit 6 = s
instance (s : Bool) (n : ℕ) : Decidable (Dom s n) := by unfold Dom; infer_instance

def pack (s : Bool) (a b c d e f : ZMod 2) : ℕ :=
  (if s then 64 else 0) + 8*a.val + 16*b.val + 32*c.val + d.val + 2*e.val + 4*f.val

def triple2 (a b c : ZMod 2) (j : ℕ) := if j = 0 then a else if j = 1 then b else c

def enc (s : Bool) (u v : ℕ → ZMod 2) := pack s (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)
def hi (n j : ℕ) := bit (n.testBit (3+j)) 1
def lo (n j : ℕ) := bit (n.testBit j) 1

theorem enc_dom (s : Bool) (u v : ℕ → ZMod 2) : Dom s (enc s u v) :=
  (show ∀ s a b c d e f, Dom s (pack s a b c d e f) by decide +kernel) _ _ _ _ _ _ _

theorem enc_val (s : Bool) (u v : ℕ → ZMod 2) (j : ℕ) (hj : j < 3) :
    hi (enc s u v) j = u j ∧ lo (enc s u v) j = v j := by
  have H : ∀ s a b c d e f, ∀ k : Fin 3,
      hi (pack s a b c d e f) k.val = triple2 a b c k.val ∧
      lo (pack s a b c d e f) k.val = triple2 d e f k.val := by decide +kernel
  interval_cases j <;> exact H s (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) ⟨_,by decide⟩

theorem unpack {s : Bool} {n : ℕ} (h : Dom s n) : enc s (hi n) (lo n) = n := by
  rw [← h.2]
  exact (show ∀ i : Fin 128, enc (i.val.testBit 6) (hi i.val) (lo i.val) = i.val by
    decide +kernel) ⟨n,h.1⟩

variable {Q : Type} [Group Q] {xs : List Q} {π : Q →* TopV} {s : Bool}

theorem std_xy (hπ : xs.map π = dirs) (i j : ℕ) (hj : j < xs.length) (hk : j < 3) :
    action π s i xs[j] (xV s) = xV s + lowV s (hi i j) ∧
    action π s i xs[j] (yV s) = yV s + lowV s (lo i j) := by
  have h (b : Bool) : bit b 0 = 0 := by cases b <;> rfl
  rw [std_at hπ s i j hj hk,std_at hπ s i j hj hk,show Y (xV s) = 0 from rfl,
    show X (yV s) = 0 from rfl,h,h,add_zero,zero_add]
  exact ⟨rfl,rfl⟩

theorem action_inj (hπ : xs.map π = dirs) (m n : ℕ) (hm : Dom s m) (hn : Dom s n)
    (he : action π s m = action π s n) : m = n := by
  have E (j : ℕ) (hj : j < 3) : hi m j = hi n j ∧ lo m j = lo n j := by
    have hl : j < xs.length := by rw [lenDirs hπ]; omega
    obtain ⟨a,b⟩ := std_xy (s := s) hπ m j hl hj
    obtain ⟨c,d⟩ := std_xy (s := s) hπ n j hl hj
    rw [he,c] at a
    rw [he,d] at b
    exact ⟨lowV_inj (add_left_cancel a.symm),lowV_inj (add_left_cancel b.symm)⟩
  calc
    m = enc s (hi m) (lo m) := (unpack hm).symm
    _ = enc s (hi n) (lo n) := by
      unfold enc
      rw [(E 0 (by decide)).1,(E 1 (by decide)).1,(E 2 (by decide)).1,
          (E 0 (by decide)).2,(E 1 (by decide)).2,(E 2 (by decide)).2]
    _ = n := unpack hn

#print axioms action_inj
end Gruppen2048.Fifth.ShortMark
