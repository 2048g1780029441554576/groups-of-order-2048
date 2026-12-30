module
public import Gruppen2048.ShortNextFormsBase

/-! Kurze Linearkombinationen als Belege für leere Wirkungen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext LastPair ThirdSingle Chain

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
variable {μ ν : A →+ ZMod 2} {i J : ℕ} {t : ℕ → A}
variable {d : Table} {f : cocycles φ} {xs : List Q} {cs : List ℕ}

def rows (d : Table) (i : ℕ) : List Pair :=
  (d.low.flatMap fun x => [(x,0),(0,x)]) ++ d.upper.map fun F => high F i

def add (u v : Pair) : Pair := (u.1 ^^^ v.1,u.2 ^^^ v.2)

def combo (es : List Pair) : ℕ → ℕ → Pair
  | 0,_ => (0,0)
  | n+1,k => add (es.getD (k &&& 127) (0,0)) (combo es n (k >>> 7))

theorem Sound.rows_hold (h : Sound d μ ν i J t f xs cs) : ∀ a ∈ rows d i, Holds μ ν J t a := by
  intro a ha
  rcases List.mem_append.mp ha with hx | hx
  · obtain ⟨w,hw,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨hl,hr⟩ := h.low w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> simp [Holds,hl,hr]
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact h.upper r hr

theorem Holds.add {p q : Pair} (hp : Holds μ ν J t p) (hq : Holds μ ν J t q) :
    Holds μ ν J t (ShortNextForms.add p q) := by
  unfold Holds at *
  simp only [ShortNextForms.add,dot_xor]
  rw [add_add_add_comm,hp,hq,add_zero]

theorem Sound.combo_hold (h : Sound d μ ν i J t f xs cs) (n k : ℕ) :
    Holds μ ν J t (combo (rows d i) n k) := by
  induction n generalizing k with
  | zero => simp [combo,Holds]
  | succ n ih =>
    rw [combo]
    apply Holds.add _ (ih _)
    by_cases hj : (k &&& 127) < (rows d i).length
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
      exact h.rows_hold _ (List.getElem_mem _)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
      simp [Holds]

inductive Reason where
  | fst
  | snd
  | eq
  | line (w : ℕ)

abbrev Hint := ℕ × ℕ
abbrev LineHint := Bool × Hint × Hint

def proveRow (es : List Pair) (h : Hint) (u : Pair) := combo es h.1 h.2 == u

def test (es : List Pair) (w : ℕ) : Reason → LineHint → Bool
  | .fst,h => proveRow es h.2.1 (w,0)
  | .snd,h => proveRow es h.2.1 (0,w)
  | .eq,h => proveRow es h.2.1 (w,w)
  | .line a,h =>
    let v := if h.1 then w ^^^ a else w
    proveRow es h.2.1 (v,0) && proveRow es h.2.2 (0,v)

def check (es : List Pair) (r : Reason) : List ℕ → List LineHint → Bool
  | [],_ => true
  | _::_,[] => false
  | a::as,h::hs => test es a r h && check es r as hs

def Reject (d : Table) (i : ℕ) (r : Reason) (hs : List LineHint) :=
  check (rows d i) r d.marks hs

theorem test_mem {es : List Pair} {r : Reason} {as : List ℕ} {hs : List LineHint}
    (hc : check es r as hs) (a : ℕ) (ha : a ∈ as) : ∃ h, test es a r h = true := by
  induction as generalizing hs with
  | nil => simp at ha
  | cons b bs ih =>
    cases hs with
    | nil => simp [check] at hc
    | cons h hs =>
      rw [check,Bool.and_eq_true] at hc
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨h,hc.1⟩
      · exact ih hc.2 ha

def Bad (μ ν : A →+ ZMod 2) (J : ℕ) (t : ℕ → A) (a : ℕ) : Reason → Prop
  | .fst => dot μ J t a = 0
  | .snd => dot ν J t a = 0
  | .eq => dot μ J t a = dot ν J t a
  | .line w => (dot μ J t a = 0 ∧ dot ν J t a = 0) ∨
    (dot μ J t a = dot μ J t w ∧ dot ν J t a = dot ν J t w)

private theorem eq_of_add {x y : ZMod 2} : x + y = 0 → x = y := by
  revert x y
  decide +kernel

theorem Sound.bad (h : Sound d μ ν i J t f xs cs) {r : Reason} {hs : List LineHint}
    (hc : Reject d i r hs) (a : ℕ) (ha : a ∈ d.marks) : Bad μ ν J t a r := by
  have one {u : Pair} {z : Hint} (e : proveRow (rows d i) z u = true) : Holds μ ν J t u := by
    rw [proveRow,beq_iff_eq] at e
    rw [← e]
    exact h.combo_hold _ _
  obtain ⟨z,hz⟩ := test_mem hc a ha
  cases r with
  | fst => simpa [Holds,Bad] using one (u := (a,0)) (z := z.2.1) hz
  | snd => simpa [Holds,Bad] using one (u := (0,a)) (z := z.2.1) hz
  | eq => exact eq_of_add (one (u := (a,a)) (z := z.2.1) hz)
  | line w =>
    simp only [test,Bool.and_eq_true] at hz
    have e₁ := one hz.1
    have e₂ := one hz.2
    cases b : z.1
    · left
      simp [Holds,b] at e₁ e₂
      exact ⟨e₁,e₂⟩
    · right
      simp [Holds,b,dot_xor] at e₁ e₂
      exact ⟨eq_of_add e₁,eq_of_add e₂⟩

theorem Sound.excludes (h : Sound d μ ν i J t f xs cs) {r : Reason} {hs : List LineHint}
    (hc : Reject d i r hs) (B : ShortNextRank.Base xs (last xs cs))
    (T : ShortNextRank.Flags φ μ ν) : series (Ext f) 3 ≠ (Ext.proj f).ker := by
  intro he
  obtain ⟨hl,hr,hd⟩ := ShortNextRank.required B T f he
  have a : (∀ x ∈ d.marks, dot μ J t x = 0) → False := by
    intro hz
    apply hl
    unfold ShortNextRank.mark
    rw [← ShortNextRank.encode_zero f (ShortNextRank.samples f xs (last xs cs)),ShortNextRank.encode_eq]
    intro u hu
    obtain ⟨x,hx,e,_⟩ := h.marks u hu
    exact e.trans (hz x hx)
  have b : (∀ x ∈ d.marks, dot ν J t x = 0) → False := by
    intro hz
    apply hr
    unfold ShortNextRank.mark
    rw [← ShortNextRank.encode_zero f (ShortNextRank.samples f xs (last xs cs)),ShortNextRank.encode_eq]
    intro u hu
    obtain ⟨x,hx,_,e⟩ := h.marks u hu
    exact e.trans (hz x hx)
  have c : (∀ x ∈ d.marks, dot μ J t x = dot ν J t x) → False := by
    intro hz
    apply hd
    rw [ShortNextRank.mark,ShortNextRank.mark,ShortNextRank.encode_eq]
    intro u hu
    obtain ⟨x,hx,e,g⟩ := h.marks u hu
    exact e.trans ((hz x hx).trans g.symm)
  cases r with
  | fst => exact a (h.bad hc)
  | snd => exact b (h.bad hc)
  | eq => exact c (h.bad hc)
  | line w =>
    by_cases ha : dot μ J t w = 0
    · apply a
      intro x hx
      rcases h.bad hc x hx with hx | hx
      · exact hx.1
      · exact hx.1.trans ha
    by_cases hb : dot ν J t w = 0
    · apply b
      intro x hx
      rcases h.bad hc x hx with hx | hx
      · exact hx.2
      · exact hx.2.trans hb
    apply c
    intro x hx
    rcases h.bad hc x hx with hx | hx
    · exact hx.1.trans hx.2.symm
    · rw [hx.1,hx.2,zcase _ ha,zcase _ hb]

#print axioms Sound.excludes
end Gruppen2048.Fifth.ShortNextForms
