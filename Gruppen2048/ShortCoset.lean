module

public import Gruppen2048.ShortVisit

/-! Gibt es genau eine Spalte mit nichtverschwindendem Maskenanteil,
so sind nur die Summen mit dieser Spalte für den Abstieg relevant. -/
@[expose] public section

namespace Gruppen2048.PC.Mark.Slope

open Gruppen2048.Binary
set_option Elab.async false
set_option maxHeartbeats 4200000

def Plan.live (u : Plan) (p : LinePair) : Bool := p.1 &&& u.mask != 0

variable {u : Plan} {j x y : ℕ} {qs : List LinePair} {q : LinePair}

private theorem off_mask {p : LinePair} (h : u.live p = false) :
    p.1 &&& u.mask = 0 := by simpa [Plan.live] using h

theorem Plan.visit_none (hz : x &&& u.mask = 0) (he : qs.filter u.live = []) :
    u.visit j qs x y = true ∧ qs.filter (fun p => !(u.live p)) = qs := by
  induction qs generalizing x y with
  | nil => simp [visit,test,hz]
  | cons p ps ih =>
    cases hp : u.live p with
    | true => simp [List.filter,hp] at he
    | false =>
      simp only [List.filter,hp,Bool.false_eq_true,ite_false] at he
      have hh := ih (y := y) hz he
      have hx : (x ^^^ p.1) &&& u.mask = 0 := by
        rw [Nat.and_xor_distrib_right,hz,off_mask hp,Nat.zero_xor]
      simp only [visit,hh.1,(ih (y := y ^^^ p.2) hx he).1,Bool.and_true,
        List.filter,hp,Bool.not_false,ite_true,hh.2,and_self]

private theorem xor_order (a b c : ℕ) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [Nat.xor_assoc,Nat.xor_comm b c,Nat.xor_assoc]

theorem Plan.visit_one (hz : x &&& u.mask = 0)
    (he : qs.filter u.live = [q])
    (hc : u.visit j (qs.filter (fun p => !(u.live p))) (x ^^^ q.1) (y ^^^ q.2) = true) :
    u.visit j qs x y = true := by
  induction qs generalizing x y with
  | nil => simp at he
  | cons p ps ih =>
    rw [visit,Bool.and_eq_true]
    cases hp : u.live p with
    | true =>
      simp only [List.filter,hp,ite_true,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      have hh := visit_none (j := j) (y := y) hz he
      simp only [List.filter,hp,Bool.not_true,Bool.false_eq_true,ite_false,hh.2] at hc
      exact ⟨hh.1,hc⟩
    | false =>
      simp only [List.filter,hp,Bool.false_eq_true,ite_false] at he
      simp only [List.filter,hp,Bool.not_false,ite_true,visit,Bool.and_eq_true] at hc
      refine ⟨ih hz he hc.1, ih ?_ he ?_⟩
      · rw [Nat.and_xor_distrib_right,hz,off_mask hp,Nat.zero_xor]
      · rw [xor_order x p.1,xor_order y p.2]
        exact hc.2

def Plan.relevant (u : Plan) (j : ℕ) (ps : List LinePair) : Bool :=
  match ps.filter u.live with
  | [p] => u.visit j (ps.filter (fun q => !(u.live q))) p.1 p.2
  | _ => u.visit j ps 0 0

def Plan.restricted (u : Plan) (j : ℕ) (ps : List LinePair) (ds : List ℕ) : Bool :=
  ps.map Prod.fst == u.axes && ps.map Prod.snd == ds.map (applyBits u.axes) &&
    u.relevant j ps

theorem Plan.restricted_sound {ds : List ℕ} (h : u.restricted j qs ds = true) :
    u.checked j qs ds = true := by
  rw [restricted,Bool.and_eq_true] at h
  apply visited_sound
  rw [visited,Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  have hh := h.2
  unfold relevant at hh
  split at hh
  next p hp =>
    apply visit_one (by simp) hp
    simpa using hh
  next => exact hh

end Gruppen2048.PC.Mark.Slope

#print axioms Gruppen2048.PC.Mark.Slope.Plan.restricted_sound
