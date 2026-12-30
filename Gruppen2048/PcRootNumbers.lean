module

public import Gruppen2048.PcLayerSquares
public import Gruppen2048.PcRootSignature
public import Gruppen2048.PcMarkQuick

/-!
# Auswertung der fünf Wurzelzahlen

Bei den betrachteten Präsentationen genügen die 128 Anfangswörter.
Die Multiplikation mit einem der 16 Elemente der letzten Schicht
verändert das Quadrat nicht.
-/

@[expose] public section

namespace Gruppen2048.PC

def countRoots (rs : Code) (a b : ℕ) : ℕ :=
  16 * ((List.range 128).filter fun i =>
    let q := Quick.fast rs i i
    q == a || q == b).length

def rootNumbers (rs : Code) : List ℕ :=
  let ab := mul rs 128 512
  let ac := mul rs 128 1024
  let abc := mul rs ab 1024
  [countRoots rs 0 0, countRoots rs 128 128, countRoots rs 512 1024,
    countRoots rs ab ac, countRoots rs abc abc]

variable {G : Type} [Group G] {rs : Code} {xs : List G}

theorem countRoots_eq (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = 11) (hterm : ([7,8,9,10] : List ℕ).all (terminal rs) = true)
    {a b : ℕ} (ha : a < 2 ^ rs.length) (hb' : b < 2 ^ rs.length) :
    countRoots rs a b = rootN (word xs a) (word xs b) := by
  classical
  have hc := hp.square_count hb hlen hterm (fun x => x = word xs a ∨ x = word xs b)
  refine Eq.trans ?_ hc.symm
  unfold countRoots
  apply congrArg (16 * ·)
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have hi' : i < 2 ^ rs.length := by
    rw [hlen]
    exact (List.mem_range.mp hi).trans (by decide)
  have he (z : ℕ) (hz : z < 2 ^ rs.length) :
      mul rs i i = z ↔ (word xs i)^2 = word xs z := by
    rw [sq, ← hp.rels.word_mul]
    exact ⟨congrArg (word xs),hp.unique (hb.mul_lt hi' hi') hz⟩
  apply Bool.eq_iff_iff.mpr
  rw [Quick.fast_eq hp.rels hp.unique hb _ _ hi' hi', Bool.or_eq_true, beq_iff_eq,
    beq_iff_eq, decide_eq_true_eq, he a ha, he b hb']

theorem rootNumbers_eq (hp : Presents rs xs) (hb : Bounded rs)
    (hlen : rs.length = 11) (hterm : ([7,8,9,10] : List ℕ).all (terminal rs) = true) :
    rootNumbers rs = rootSignature (word xs 128) (word xs 512) (word xs 1024) := by
  have ht {a b : ℕ} (h1 : a < 2 ^ rs.length) (h2 : b < 2 ^ rs.length) :=
    countRoots_eq hp hb hlen hterm h1 h2
  have h0 : 0 < 2 ^ rs.length := Nat.two_pow_pos _
  have hw : 128 < 2 ^ rs.length := by rw [hlen]; decide
  have ha : 512 < 2 ^ rs.length := by rw [hlen]; decide
  have hc : 1024 < 2 ^ rs.length := by rw [hlen]; decide
  have hwa := hb.mul_lt hw ha
  have hwc := hb.mul_lt hw hc
  have hwac := hb.mul_lt hwa hc
  simp only [rootNumbers,rootSignature,ht h0 h0,ht hw hw,ht ha hc,ht hwa hwc,ht hwac hwac,
    hp.rels.word_mul,word_zero]

end Gruppen2048.PC
