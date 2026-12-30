module

public import Gruppen2048.Bits
public import Gruppen2048.Probe

/-! Ein Entscheidungsbaum benötigt je Matrix nur die Rangproben entlang
des zugehörigen Pfads. Ein Blatt darf eine beliebige natürliche Zahl tragen.
Das Trennungskriterium prüft am Ende, dass diese Zahlen verschieden sind. -/

@[expose] public section

namespace Gruppen2048.Binary

variable {d : ℕ} {cols : List ℕ} {g : BasisChange d}

def coefficients (p : List Bool) : List F := (p.map fun b => if b then (1 : F) else 0) ++ [1]

def evalBits (m : List ℕ) (x : ℕ) : List Bool → ℕ
  | [] => x
  | b::bs => (if b then x else 0) ^^^ applyBits m (evalBits m x bs)

theorem evalBits_lt {x : ℕ} (hm : ∀ c ∈ cols, c < 2 ^ d) (hx : x < 2^d) (p : List Bool) :
    evalBits cols x p < 2^d := by
  cases p with
  | nil => exact hx
  | cons b bs =>
    rw [evalBits]
    exact Nat.xor_lt_two_pow (by split <;> first | exact hx | exact Nat.two_pow_pos _) (applyBits_lt hm _)

theorem Encodes.eval (h : Encodes g cols) (p : List Bool) (x : ℕ) :
    unpack d (evalBits cols x p) = probeFun g (coefficients p) (unpack d x) := by
  induction p with
  | nil => simp [evalBits, coefficients, probeFun]
  | cons b bs ih =>
    rw [evalBits, unpack_xor, h.apply, ih]
    change _ = probeFun g ((if b then (1 : F) else 0) :: coefficients bs) _
    rw [probeFun_cons]
    cases b <;> simp

theorem unpack_pow (i : Fin d) : unpack d (2^i.val) = unit i := by
  funext j
  simp [unpack, unit, Nat.testBit_two_pow, Fin.val_inj]

def probeNumber (d : ℕ) (m : List ℕ) (p : List Bool) : ℕ :=
  d - bitRank ((List.range d).map fun i => evalBits m (2^i) p)

theorem Encodes.probeNumber_eq (h : Encodes g cols) (p : List Bool) :
    probeNumber d cols p = probeNullity g (coefficients p) := by
  let f := probe g (coefficients p)
  unfold probeNumber
  rw [bitRank_range (f := f) (by simp)]
  · have hs := f.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hs
    exact Nat.sub_eq_of_eq_add (hs.symm.trans (Nat.add_comm _ _))
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact evalBits_lt h.2.1 (Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi)) _
  · intro i
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_map, List.getElem_range, h.eval, unpack_pow]
    rfl

inductive ProbeTree
  | tag (n : ℕ)
  | branch (p : List Bool) (cut : ℕ) (low high : ProbeTree)

def ProbeTree.run (ask : List Bool → ℕ) : ProbeTree → ℕ
  | .tag n => n
  | .branch p cut l r => if ask p < cut then l.run ask else r.run ask

def classify (d : ℕ) (t : ProbeTree) (cols : List ℕ) : ℕ :=
  t.run (probeNumber d cols)

noncomputable def classTag (t : ProbeTree) (g : BasisChange d) :=
  t.run (fun p => probeNullity g (coefficients p))

theorem classTag_conj (t : ProbeTree) (g g' : BasisChange d) (h : IsConj g g') :
    classTag t g = classTag t g' :=
  congrArg (fun f => t.run f) (funext fun p => probeNullity_isConj h (coefficients p))

theorem Encodes.classify_eq (h : Encodes g cols) (t : ProbeTree) :
    classify d t cols = classTag t g :=
  congrArg (fun f => t.run f) (funext fun p => h.probeNumber_eq p)

noncomputable def decode (d : ℕ) (m : List ℕ) : BasisChange d := by
  classical
  exact if h : GoodMatrix d m then (exists_basis h).choose else 1

theorem decode_encodes (h : GoodMatrix d cols) : Encodes (decode d cols) cols := by
  unfold decode
  rw [dite_eq_left h]
  exact (exists_basis h).choose_spec

noncomputable def representatives (d : ℕ) (ms : List (List ℕ)) (ws : List ℕ) :=
  (ms.zip ws).map (fun p => (decode d p.1, p.2))

theorem representatives_weights {ms : List (List ℕ)} {ws : List ℕ}
    (d : ℕ) (hl : ms.length = ws.length) :
    (representatives d ms ws).map Prod.snd = ws := by
  rw [representatives, List.map_map]
  exact List.map_snd_zip hl.ge

theorem representatives_values {ms : List (List ℕ)} {ws : List ℕ}
    (d : ℕ) (hl : ms.length = ws.length) :
    (representatives d ms ws).map Prod.fst = ms.map (decode d) := by
  conv_rhs => rw [← List.map_fst_zip hl.le, List.map_map]
  rw [representatives, List.map_map]
  rfl

theorem representatives_checked {ms : List (List ℕ)} {ws : List ℕ} {t : ProbeTree}
    (hl : ms.length = ws.length)
    (hg : ∀ m ∈ ms, GoodMatrix d m)
    (hs : ms.map (classify d t) = List.range ms.length)
    (hc : CentralBounds d ms ws) (hw : ws.sum = frames d d) :
    ClassList (representatives d ms ws) := by
  have good (p) (hp : p ∈ ms.zip ws) := decode_encodes (hg p.1 (List.of_mem_zip hp).1)
  constructor
  · apply pairwise_not_isConj_of_invariant (classTag t) (classTag_conj t)
    have he : (representatives d ms ws).map (fun p => classTag t p.1) = ms.map (classify d t) := by
      conv_rhs => rw [← List.map_fst_zip hl.le, List.map_map]
      rw [representatives, List.map_map]
      exact List.map_congr_left (fun p hp => ((good p hp).classify_eq t).symm)
    rw [he, hs]
    exact List.nodup_range
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact hc p hp _ (good p hp)
  · rw [representatives_weights d hl, hw]

end Gruppen2048.Binary
