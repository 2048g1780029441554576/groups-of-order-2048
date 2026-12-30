module
public import Gruppen2048.FlatVInside
public import Gruppen2048.FlatVRank
public import Gruppen2048.FlatVSigns

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N}

theorem Regular.first (h : Regular p) : series p.M 1 ≤ i.phi.map p.inc := by
  let u := bitHom (Index.odd (i:=i)) (o1 i.old) Index.odd_mulN
  have hh (x : i.N) : u x = 1 ↔ x ∈ i.phi := by
    change Multiplicative.ofAdd (fi (Index.odd x)) = (1 : Multiplicative F) ↔ Index.odd x = false
    cases Index.odd x <;> decide +kernel
  have he {x y : i.N} (hx : Index.odd x = Index.odd y) : u x = u y :=
    congrArg (fun b => Multiplicative.ofAdd (fi b)) hx
  exact p.first u hh (fun x => he (h.r.odd x)) (fun x => he (h.s.odd x))
    (fun x => he (h.t.odd x)) (h.phi _ (by simp [rows])) (h.phi _ (by simp [rows]))
    (h.phi _ (by simp [rows])) (h.phi _ (by simp [rows])) (h.phi _ (by simp [rows]))
    (h.phi _ (by simp [rows]))

theorem Regular.upper (h : Regular p) (n) (hn : 2 ≤ n) (hl : n ≤ 6) :
    series p.M n ≤ (i.floor n).map p.inc := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact p.advance 1 h.first Index.floor_phi Index.phi_sq Index.phi_br h.r.phi h.s.phi h.t.phi
  | succ n hn ih =>
    refine p.advance n (ih (by omega)) (Index.floor_le (by omega) hl) ?_
      (Index.floor_br (by omega) hl) (h.r.floor n hn hl) (h.s.floor n hn hl) (h.t.floor n hn hl)
    intro x hx
    by_cases h : n+2 ≤ 6
    · have he := Index.floor_sq (by omega) (by omega) x hx
      rw [min_eq_right h] at he
      exact Index.floor_le (by omega) h he
    have hc : n = 5 := by omega
    subst n
    exact Index.floor_sq (by decide : 1 ≤ 5) (by decide) x hx

theorem Valid.first_eq (h : Valid p) : series p.M 1 = i.phi.map p.inc :=
  le_antisymm h.first (phi_lower (h.reached p.own).1 (h.reached p.own).2)

theorem Valid.level (h : Valid p) (n) (hn : 2 ≤ n) (hl : n ≤ 6) :
    series p.M n = (i.floor n).map p.inc :=
  le_antisymm (h.upper _ hn hl) (floor_lower (h.reached p.own).1 _ hn hl)

theorem Index.size_floor (i : Index) (n) (hn : 2 ≤ n) (hl : n ≤ 6) :
    Nat.card (i.floor n) = qty n := by
  rw [Index.floor,Index.card_image i.step.inc i.step.inj,Index.cardH _ _ (by omega) hl]

theorem Valid.shape (h : Valid p) : Shape p.M 4 3 2 := by
  constructor
  · intro n
    rcases n with _|_|n
    · rw [series_zero,Subgroup.card_top,p.card,i.size];rfl
    · rw [h.first_eq,Index.card_image p.inc p.inj,i.card_phi];rfl
    by_cases hl : n+2 ≤ 6
    · rw [h.level _ (by omega) hl,Index.card_image p.inc p.inj,i.size_floor _ (by omega) hl]
      have hn : n ≤ 4 := by omega
      interval_cases n <;> rfl
    have hb : series p.M (n+2) = ⊥ := by
      apply eq_bot_iff.mpr
      refine (series_antitone (by omega : 6 ≤ n+2)).trans ?_
      rw [h.level 6 (by decide) (by decide)]
      rintro _ ⟨_,⟨k,hk,rfl⟩,rfl⟩
      rw [dep_last _ k hk,map_one,map_one]
      exact one_mem _
    rw [hb,Subgroup.card_bot,List.drop_eq_nil_of_le (by simp [layers]; omega)]
    rfl
  intro x hx
  obtain ⟨k,hk,rfl⟩ := h.upper 2 (by decide) (by decide) hx
  rw [h.level 4 (by decide) (by decide),← map_pow]
  exact ⟨_,Index.floor_sq (by decide : 1 ≤ 2) (by decide) _ hk,rfl⟩
end Gruppen2048.Flat.V
