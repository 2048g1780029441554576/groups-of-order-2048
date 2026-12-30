module

public import Gruppen2048.PcTerminal
public import Gruppen2048.PcCheck

/-!
# Numerische Isomorphieinvarianten für binäre Präsentationen

Eine `Probe` beschreibt eine Eigenschaft eines einzelnen Gruppenelements.
Die Auswertung auf Wörtern ist ausführbar, ihre Bedeutung als Prädikat auf
der dargestellten Gruppe ist davon unabhängig. Der Zähler teilt den Bereich
der Wortnummern in zwei gleich große Hälften, um die Rekursionstiefe klein
zu halten.
-/

@[expose] public section

namespace Gruppen2048.PC

/-- Diese Zahl hängt nur vom Isomorphietyp der dargestellten Gruppe ab. -/
def Invariant (f : Code → ℕ) : Prop :=
  ∀ {G H : Type} [Group G] [Group H] {rs ss : Code} {xs : List G} {ys : List H},
    Presents rs xs → Presents ss ys → Bounded rs → Bounded ss → G ≃* H → f rs = f ss

/-- Zahl der Treffer im Intervall [lo, lo + 2^n). -/
def countRange (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => (p lo).toNat
  | n+1, lo => countRange p n lo + countRange p n (lo + 2 ^ n)

theorem countRange_sum (p : ℕ → Bool) (n lo : ℕ) :
    countRange p n lo = ∑ i ∈ Finset.range (2 ^ n), (p (lo + i)).toNat := by
  induction n generalizing lo with
  | zero => simp [countRange]
  | succ n ih =>
    rw [countRange, pow_succ, Nat.mul_two, Finset.sum_range_add, ih, ih]
    simp only [Nat.add_assoc]

/-- Ausführbare Zählung auf sämtlichen Wörtern einer Präsentation. -/
def countWords (rs : Code) (test : ℕ → Bool) : ℕ :=
  countRange test rs.length 0

variable {G H : Type} [Group G] [Group H] {rs ss : Code} {xs : List G} {ys : List H}

/-- Ein beliebiger korrekter Test liefert die Kardinalität des entsprechenden
Prädikats in der präsentierten Gruppe. -/
theorem Presents.countWords_eq (hp : Presents rs xs) (test : ℕ → Bool) (P : G → Prop)
    (ht : ∀ i < 2 ^ rs.length, test i = true ↔ P (word xs i)) :
    countWords rs test = Nat.card {g : G // P g} := by
  classical
  have : Finite G := Finite.of_equiv _ hp.indexEquiv
  let : Fintype G := Fintype.ofFinite G
  unfold countWords
  rw [countRange_sum, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp only [Nat.zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (test i).toNat)]
  apply Fintype.sum_equiv hp.indexEquiv
  intro i
  rw [hp.indexEquiv_apply, ← ht _ i.isLt]
  cases test i.val <;> simp

namespace Invariant

/-- Allgemeines Kriterium für die Invarianz eines programmierten Zählers. -/
theorem of_count (test : Code → ℕ → Bool) (P : ∀ {K : Type} [Group K], K → Prop)
    (ht : ∀ {K : Type} [Group K] {rs : Code} {xs : List K}, Presents rs xs →
      Bounded rs → ∀ i < 2 ^ rs.length, test rs i = true ↔ P (word xs i))
    (he : ∀ {K L : Type} [Group K] [Group L] (e : K ≃* L) (x : K), P x ↔ P (e x)) :
    Invariant (fun rs => countWords rs (test rs)) := by
  intro G H _ _ rs ss xs ys hp hq hb hb' e
  dsimp only
  rw [hp.countWords_eq _ P (ht hp hb), hq.countWords_eq _ P (ht hq hb')]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv (he e))

end Invariant

namespace Quick

/-- Multiplikation mit Abkürzungen für die leeren Teilwörter. -/
def prod : Code → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | r :: rs, a, b =>
    if a == 0 then b else if b == 0 then a else
    let x := a >>> 1
    let y := b >>> 1
    let u := if a.testBit 0 then eval (prod rs) r.images y else y
    let v := prod rs x u
    Nat.bit (a.testBit 0 ^^ b.testBit 0)
      (if a.testBit 0 && b.testBit 0 then prod rs v r.sq else v)

private theorem mul_left (hb : Bounded rs) (b : ℕ) (h : b < 2 ^ rs.length) :
    mul rs 0 b = b := by
  have hm := smul_base hb 0 ⟨0,0⟩ ⟨b,0⟩ (Nat.two_pow_pos _) h
  rw [smul_zero_base_left _ _ _ _ rfl h] at hm
  exact hm.symm

private theorem mul_right (hb : Bounded rs) (a : ℕ) (h : a < 2 ^ rs.length) :
    mul rs a 0 = a := by
  have hm := smul_base hb 0 ⟨a,0⟩ ⟨0,0⟩ h (Nat.two_pow_pos _)
  rw [smul_zero_base_right _ _ _ _ h rfl] at hm
  exact hm.symm

private theorem eval_eq (hb : Bounded rs) {f : ℕ → ℕ → ℕ}
    (hf : ∀ a b, a < 2 ^ rs.length → b < 2 ^ rs.length → f a b = mul rs a b)
    {as : List ℕ} (ha : ∀ a ∈ as, a < 2 ^ rs.length) (n : ℕ) :
    eval f as n = eval (mul rs) as n := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih =>
    rw [List.forall_mem_cons] at ha
    rw [eval, eval, ih ha.2]
    split
    · exact hf _ _ (hb.eval_lt ha.2 _) ha.1
    · rfl

theorem prod_eq (hb : Bounded rs) (a b : ℕ)
    (ha : a < 2 ^ rs.length) (hb' : b < 2 ^ rs.length) :
    prod rs a b = mul rs a b := by
  induction rs generalizing a b with
  | nil => rfl
  | cons r rs ih =>
    rw [prod]
    split
    next h =>
      rw [beq_iff_eq] at h
      subst a
      exact (mul_left hb b hb').symm
    split
    next h =>
      rw [beq_iff_eq] at h
      subst b
      exact (mul_right hb a ha).symm
    obtain ⟨hr, _, hs, hi⟩ := hb
    let u := if a.testBit 0 then eval (mul rs) r.images (b >>> 1) else b >>> 1
    have hu : u < 2 ^ rs.length := ite_lt_bound (hr.eval_lt hi _) (shr_one_lt hb')
    have hv := hr.mul_lt (shr_one_lt ha) hu
    simp only [eval_eq hr (ih hr) hi, mul]
    rw [ih hr _ _ (shr_one_lt ha) hu, ih hr _ _ hv hs]

end Quick

namespace Quick

def powTwo (rs : Code) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => powTwo rs k (prod rs x x)

def central (rs : Code) (x : ℕ) : Bool :=
  (List.range rs.length).all (fun i => prod rs x (2 ^ i) == prod rs (2 ^ i) x)

end Quick

/-- Der Parameter k steht für die Potenz 2^k, insbesondere prüft
`.killed 1` das Quadrat und `.central 0` das Element selbst. -/
inductive Probe where
  | killed (k : ℕ)
  | central (k : ℕ)
  | both (p q : Probe)
  | neg (p : Probe)
  deriving DecidableEq, Repr

namespace Probe

def test : Probe → Code → ℕ → Bool
  | .killed k, rs, x => Quick.powTwo rs k x == 0
  | .central k, rs, x => Quick.central rs (Quick.powTwo rs k x)
  | .both p q, rs, x => p.test rs x && q.test rs x
  | .neg p, rs, x => !p.test rs x

def count (p : Probe) (rs : Code) : ℕ := countWords rs (p.test rs)

def holds : Probe → G → Prop
  | .killed k, x => x ^ (2 ^ k : ℕ) = 1
  | .central k, x => x ^ (2 ^ k : ℕ) ∈ Subgroup.center G
  | .both p q, x => p.holds x ∧ q.holds x
  | .neg p, x => ¬ p.holds x

end Probe

namespace Quick

theorem powTwo_spec (hp : Presents rs xs) (hb : Bounded rs) (k x : ℕ)
    (hx : x < 2 ^ rs.length) :
    powTwo rs k x < 2 ^ rs.length ∧ word xs (powTwo rs k x) = word xs x ^ (2 ^ k : ℕ) := by
  induction k generalizing x with
  | zero => simp [powTwo, hx]
  | succ k ih =>
    rw [powTwo, prod_eq hb x x hx hx]
    obtain ⟨hl, he⟩ := ih _ (hb.mul_lt hx hx)
    exact ⟨hl, by rw [he, hp.rels.word_mul, ← sq, ← pow_mul, pow_succ' 2 k]⟩

theorem central_iff (hp : Presents rs xs) (hb : Bounded rs) (x : ℕ)
    (hx : x < 2 ^ rs.length) :
    central rs x = true ↔ word xs x ∈ Subgroup.center G := by
  simp only [central, List.all_eq_true, List.mem_range, beq_iff_eq, hp.mem_center_iff]
  have comm (i : ℕ) (hi : i < rs.length) :
      prod rs x (2 ^ i) = prod rs (2 ^ i) x ↔
      word xs (2 ^ i) * word xs x = word xs x * word xs (2 ^ i) := by
    have hi' : 2 ^ i < 2 ^ rs.length := Nat.pow_lt_pow_right (by decide) hi
    rw [prod_eq hb _ _ hx hi', prod_eq hb _ _ hi' hx,
      ← hp.rels.word_mul, ← hp.rels.word_mul]
    exact ⟨fun h => congrArg _ h.symm,
      fun h => hp.unique (hb.mul_lt hx hi') (hb.mul_lt hi' hx) h.symm⟩
  constructor
  · intro h g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hi' : i < rs.length := by rwa [← hp.rels.length]
    simpa only [word_single xs i hi] using (comm i hi').mp (h i hi')
  · intro h i hi
    have hi' : i < xs.length := by rwa [hp.rels.length]
    apply (comm i hi).mpr
    rw [word_single xs i hi']
    exact h _ (List.getElem_mem hi')

end Quick

namespace Probe

theorem test_iff (p : Probe) (hp : Presents rs xs) (hb : Bounded rs) (x : ℕ)
    (hx : x < 2 ^ rs.length) : p.test rs x = true ↔ p.holds (word xs x) := by
  induction p with
  | killed k =>
    obtain ⟨hl, he⟩ := Quick.powTwo_spec hp hb k x hx
    rw [test, holds, beq_iff_eq, ← he]
    exact ⟨fun h => by rw [h, word_zero], hp.eq_zero_of_word_eq_one hl⟩
  | central k =>
    obtain ⟨hl, he⟩ := Quick.powTwo_spec hp hb k x hx
    rw [test, holds, Quick.central_iff hp hb _ hl, he]
  | both p q ih₁ ih₂ => rw [test, holds, Bool.and_eq_true, ih₁, ih₂]
  | neg p ih => rw [test, holds, Bool.not_eq_true', ← Bool.not_eq_true, ih]

theorem holds_equiv (p : Probe) (e : G ≃* H) (x : G) : p.holds x ↔ p.holds (e x) := by
  induction p with
  | killed k =>
    rw [holds, holds, ← map_pow, ← map_one e, e.injective.eq_iff]
  | central k =>
    rw [holds, holds, ← map_pow, ← Subgroup.map_center_eq e]
    exact ⟨Subgroup.mem_map_of_mem e.toMonoidHom, fun h => by
      obtain ⟨w, hw, he⟩ := Subgroup.mem_map.mp h
      rwa [← e.injective he]⟩
  | both p q ih₁ ih₂ => rw [holds, holds, ih₁, ih₂]
  | neg p ih => rw [holds, holds, ih]

theorem count_eq (p : Probe) (hp : Presents rs xs) (hb : Bounded rs) :
    p.count rs = Nat.card {g : G // p.holds g} :=
  hp.countWords_eq _ _ (p.test_iff hp hb)

theorem invariant (p : Probe) : Invariant p.count := by
  intro G H _ _ rs ss xs ys hp hq hb hb' e
  rw [p.count_eq hp hb, p.count_eq hq hb']
  exact Nat.card_congr (e.toEquiv.subtypeEquiv (p.holds_equiv e))

end Probe
end Gruppen2048.PC
