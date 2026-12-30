module

public import Gruppen2048.CubicFoldGain

/-! Eine überprüfbare Tabelle für einen einzelnen Träger. Kleinere
Träger stehen weiter hinten. Die Zahl der benötigten Einträge ergibt
sich aus der eingeschränkten Wirkung und wird unabhängig nachgezählt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

open Gruppen2048.Binary.Third.Interval

variable {d m k : ℕ} {P : First d} {ps : Places} {ts : List Test}
    {gs xs : List ℕ}

theorem distinct_carriers {A : Type} (d : ℕ) (rows : List A) (v : A → List ℕ)
    (h : (rows.map (fun a => spanMask d (v a))).Nodup) :
    (rows.map (fun a => carrier d (v a))).Nodup := by
  rw [List.Nodup,List.pairwise_map] at h ⊢
  exact h.imp (fun ne he => ne (spanMask_eq he))

structure Record where
  basis : List ℕ
  cols : List ℕ
  amount : ℕ

namespace Record

def valid (d : ℕ) (gs xs : List ℕ) (a : Record) : Bool :=
  let v := a.basis
  boundedRank (d+1) v == v.length && decide (v.length ≤ 6) &&
    boundedRank (d+1) (v.map (actTarget d gs) ++ v) == v.length &&
    insideCheck d gs v a.cols &&
    boundedRank (d+1) (v ++ xs) == boundedRank (d+1) xs

def smaller (d : ℕ) (a b : Record) : Bool :=
  decide (b.basis.length < a.basis.length) &&
    boundedRank (d+1) (b.basis ++ a.basis) == a.basis.length

def step (d m k : ℕ) (ps : Places) (ts : List Test) (gs xs : List ℕ)
    (a : Record) (rows : List Record) : Bool :=
  let prev := rows.filter (smaller d a)
  valid d gs xs a &&
    prev.length == properCount a.basis.length a.cols &&
    decide (prev.map (fun b => spanMask d b.basis)).Nodup &&
    (prev.map amount).sum + a.amount == gainBelow d m k ps ts gs a.basis xs

def table (d m k : ℕ) (ps : Places) (ts : List Test) (gs xs : List ℕ) :
    List Record → Bool
  | [] => true
  | a :: rows => step d m k ps ts gs xs a rows && table d m k ps ts gs xs rows

def Good (P : First d) (xs : List ℕ) (k : ℕ) (a : Record) : Prop :=
  Module.finrank F (carrier d a.basis) = a.basis.length ∧
  Stable (pullPair P) (carrier d a.basis) ∧
  a.amount = gain P (carrier d a.basis) (carrier d xs) k

theorem smaller_ok {a b : Record} (ha : boundedRank (d+1) a.basis = a.basis.length)
    (hb : Good P xs k b) (hs : smaller d a b = true) :
    carrier d b.basis < carrier d a.basis ∧ Stable (pullPair P) (carrier d b.basis) := by
  simp only [smaller,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  refine ⟨lt_of_le_of_ne ((carrier_le_iff _ _ _).mpr (hs.2.trans ha.symm)) ?_,hb.2.1⟩
  intro he
  have hr := hb.1
  rw [he,← carrier_rank,ha] at hr
  exact hs.1.ne hr.symm

theorem step_ok (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hk : k ≤ 5) {a : Record} {rows : List Record}
    (hs : step d m k ps ts gs xs a rows = true)
    (ih : ∀ b ∈ rows, Good P xs k b) : Good P xs k a := by
  simp only [step,valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,h6⟩,hL⟩,hc⟩,hK⟩,hlen⟩,hn⟩,hv⟩ := hs
  have hl := (carrier_stable hg a.basis).mpr (hL.trans hr.symm)
  refine ⟨(carrier_rank _ _).symm.trans hr,hl,?_⟩
  let prev := rows.filter (smaller d a)
  let := Fintype.ofFinite (StrictUnder P (carrier d a.basis))
  have hs' : (prev.map amount).sum =
      ∑ J : StrictUnder P (carrier d a.basis), gain P J.val (carrier d xs) k := by
    refine verified_sum (p := fun J => J < carrier d a.basis ∧ Stable (pullPair P) J)
      prev (fun b => carrier d b.basis) amount (fun J => gain P J (carrier d xs) k)
      (distinct_carriers d prev basis hn) (hlen.trans (properCount_eq hg hr h6 hl hc)) ?_ ?_
    · intro b hb
      obtain ⟨hm,hb'⟩ := List.mem_filter.mp hb
      exact smaller_ok hr (ih b hm) hb'
    · intro b hb
      exact (ih b (List.mem_filter.mp hb).1).2.2
  rw [gainBelow_eq hp ht hg hr hl hK hk,← hs'] at hv
  exact Nat.add_left_cancel hv

theorem table_ok (hp : GoodPlaces d m ps) (ht : Covers d ts)
    (hg : DualColumns P gs) (hk : k ≤ 5) (rows : List Record)
    (h : table d m k ps ts gs xs rows = true) : ∀ a ∈ rows, Good P xs k a := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    rw [table,Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact step_ok hp ht hg hk h.1 (ih h.2)
    · exact ih h.2 b hm

theorem piece_ok (hp : GoodPlaces d m ps) (ht : Covers d ts)
    (hg : DualColumns P gs) {e : ℕ} {a : Record} {rows : List Record}
    (hk : e - a.basis.length ≤ 5)
    (h : table d m (e - a.basis.length) ps ts gs a.basis (a :: rows) = true) :
    pieceCount P (carrier d a.basis) e = a.amount := by
  obtain ⟨hr,_,ha⟩ := table_ok hp ht hg hk _ h a List.mem_cons_self
  unfold pieceCount
  rw [hr]
  exact ha.symm

end Record

end Gruppen2048.Binary.Third.Pairing.Fold
