module
public import Gruppen2048.ShortMarkRun

/-! Vergleich der Primkette mit den Matrizen der H²-Rechnung. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC State Descent Gruppen2048.Fifth.Sym ShortNextForms
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {s : Bool} {π : Q →* TopV} {xs : List Q} {rs : Code} {i : ℕ}

def matrix (s : Bool) (i : ℕ) (N : Act) : Prop :=
  ∀ k : Fin 4, ∀ p : Fin 3,
    (if k.val < 3 then lowV s (bit (i.testBit (3+k.val)) (X ((basisV s).g p.val)) +
      bit (i.testBit k.val) (Y ((basisV s).g p.val))) else 0) =
      (basisV s).pr (fun q => num (N k.val p.val q))

instance (s : Bool) (i : ℕ) (N : Act) : Decidable (matrix s i N) := by unfold matrix; infer_instance

theorem matrix_ok (hπ : xs.map π = dirs) (hi : 0 < i) (hd : Dom s i)
    {N : Act} (hn : matrix s i N) :
    Sym.Fits (basisV s) ((modelV hπ hi hd.1 hd.2).op xs) N := by
  intro k hk p hp
  have he := hn ⟨k,hk⟩ ⟨p,hp⟩
  change ShortNextForms.step (action π s i) xs k ((basisV s).g p) = _
  rw [← he]
  by_cases h : k < 3
  · have hl : k < xs.length := by rw [lenDirs hπ]; omega
    rw [ShortNextForms.step,if_pos h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some,
        delta_eq,std_at hπ s i k hl h,add_sub_cancel_left,if_pos h]
  · rw [ShortNextForms.step,if_neg h,if_neg h]; rfl

abbrev Turns := List (List UC × Turn)
def meets (a : Move s × ℕ) (t : List UC × Turn) : Prop :=
  a.1.1 = t.2.ns ∧ a.2 = t.2.p ∧ ∀ p : Fin 3,
    mix a.1.2 ((basisV s).pr fun q => num (t.2.B p.val q)) = (basisV s).g p.val

instance (a : Move s × ℕ) (t : List UC × Turn) : Decidable (meets a t) := by unfold meets; infer_instance

def aligned : List (Move s × ℕ) → Turns → Bool
  | [],[] => true
  | a::l,t::r => decide (meets a t) && aligned l r
  | _,_ => false

theorem match_turns (rs : Code) : ∀ {l : List (Move s × ℕ)} {r : Turns} {ps : List (pairs (action π s i) × ℕ)},
    List.Forall₂ (RepPair xs) l ps → aligned l r = true →
    List.Forall₂ (fun t g => Sym.Fit (basisV s) rs xs t.2 g) r ps
  | [],[],_,.nil,_ => .nil
  | [],_::_,_,_,h => by contradiction
  | _::_,[],_,_,h => by contradiction
  | a::l,t::r,g::ps,.cons ha hl,h => by
    obtain ⟨hm,ht⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨hn,hp,hb⟩ := of_decide_eq_true hm
    obtain ⟨⟨he,hz,hxy⟩,he'⟩ := ha
    refine .cons ⟨?_,?_,hp.symm.trans he'⟩ (match_turns rs hl ht)
    · rw [← hn]; exact he
    · intro p h3
      have hh := hb ⟨p,h3⟩
      rw [← hxy,mix_pic (fixed_inv hz)] at hh
      rw [AddEquiv.symm_apply_eq] at hh
      exact hh.symm

#print axioms matrix_ok
#print axioms match_turns
end Gruppen2048.Fifth.ShortMark
