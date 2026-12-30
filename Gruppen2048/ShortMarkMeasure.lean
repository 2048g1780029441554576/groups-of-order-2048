module
public import Gruppen2048.ShortMarkBundle

/-! Eine geprüfte Wirkungskette und eine Klassenrechnung ergeben genau einen Summanden. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC PC.ShortMark State Descent Gruppen2048.Fifth.Sym
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {rs : Code} {xs : List Q} {π : Q →* TopV}
  {m : ℕ → ℕ → ℕ} {l : Raw} {s : Bool} {i a : ℕ} {N : Act}
  {O : List ℕ} {cs : List (Option (List ℕ))} {ts : List (Move s × ℕ)} {r : Turns}

theorem measure (D : Ready rs xs π) (hm : Full.Rule rs xs m) (hl : Initial xs l)
    (hi : 0 < i) (hd : Dom s i) (hn : matrix s i N)
    (hr : run (times m) next i (beginMoves s rs.length l) cs = some (O,ts))
    (ha : aligned ts r = true)
    (count : ∀ {op : Op (V s)}, Sym.Frame op (action π s i) rs xs ShortNextForms.switches 36 →
       Sym.Fits (basisV s) op N → ShortNextRank.Flags (action π s i) (fstV s) (sndV s) →
       ShortNextRank.Base xs (ShortNextForms.last xs [6,7]) →
       ∀ ps : List (pairs (action π s i) × ℕ), List.Forall₂ (fun t g => Sym.Fit (basisV s) rs xs t.2 g) r ps →
       Prim ps → Cnt (cl (ps.map Prod.fst)) {x : Classes (action π s i) | FullClass x} a) :
    Bundle π O a := by
  let : Finite Q := D.pres.finite
  obtain ⟨ho,ps,hps,pp,cp⟩ := descend hm D.pres D.dirs_eq D.one hl hi hd hr
  let M := modelV D.dirs_eq hi hd.1 hd.2
  have hf : Sym.Frame (M.op xs) (action π s i) rs xs ShortNextForms.switches 36 :=
    ⟨D.bound,D.pres,D.len.symm,M.flags D.one,by decide +kernel,D.size⟩
  have h := count hf (matrix_ok D.dirs_eq hi hd hn) M.T D.base ps (match_turns rs hps ha) pp
  rw [cp] at h
  exact single hd ho (numbered ⟨xs,D.pres⟩
    (shape_ext D.shape (sizeV s) D.base M.T (lowV s) lowV_inj lowV_ker) h)

def boundedMul (rs : Code) (a b : ℕ) := PC.mul rs (a % 2^rs.length) (b % 2^rs.length)
theorem rule (D : Ready rs xs π) : Full.Rule rs xs (boundedMul rs) where
  lt a b := D.bound.mul_lt (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  word a b := by rw [boundedMul,D.pres.rels.word_mul,Relations.word_mod_code D.pres.rels,
      Relations.word_mod_code D.pres.rels]

theorem finish {gs : Mark.Moves} (M : Mark.Marked [3,3,2] rs gs)
    (hl : rs.length = 8) (hr : Relations rs dirs)
    (hc : (relators rs (List.replicate 8 (1 : Multiplicative ℤ))).length = 36)
    (h01 : sinks rs 0 3) (h12 : sinks rs 3 6)
    (f : ∀ {G : Type} [Group G] {ys : List G} {ρ : G →* TopV}, Ready rs ys ρ →
      number target 3 rs = a) : number target 3 rs = a := by
  obtain ⟨G,_,hq,ys,hp⟩ := M.sound
  obtain ⟨ρ,D⟩ := ready hq hp M.bound hl hr hc h01 h12
  exact f D

#print axioms measure
#print axioms finish
end Gruppen2048.Fifth.ShortMark
