module

public import Gruppen2048.FifthMove

/-! Vektoren über K = ℤ/4 × ℤ/2 als Bitzeilen: Auswertung von Formen, Linearkombinationen
und Ordnungen von Erzeugnissen, alles im Kernel berechenbar. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

abbrev K := ZMod 4 × ZMod 2

/-- ℤ/2 → 2ℤ/4. -/
def dbl : ZMod 2 →+ ZMod 4 where
  toFun y := if y = 0 then 0 else 2
  map_zero' := rfl
  map_add' := by decide

theorem dbl_injective : Function.Injective dbl := by decide

instance : Coef K where
  δ := { toFun := fun a => (dbl a.2,0), map_zero' := rfl, map_add' := by decide }
  sq := by decide
  two := by decide
  four := by decide

def ent2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Eintrag j einer Zeile: Bits j (ℤ/4) und J+j (ℤ/2). -/
def unp (J : ℕ) (u : ℕ × ℕ) (j : ℕ) : K :=
  if j < J then (row u j,ent2 (u.2.testBit (J+j))) else 0

/-- Einbettung nach ℤ/4-Folgen. -/
def emb (J : ℕ) (v : ℕ → K) : Seq := fun i =>
  if i < J then (v i).1 else if i < 2*J then dbl (v (i-J)).2 else 0

theorem emb_add (J : ℕ) (v w : ℕ → K) : emb J (v+w) = emb J v + emb J w := by
  funext i
  simp only [emb,Pi.add_apply]
  split
  · rfl
  · split
    · exact map_add dbl _ _
    · simp

/-- Zeilen, deren hintere Einträge in 2ℤ/4 liegen. -/
def Fits (J : ℕ) (u : ℕ × ℕ) : Bool := decide (u.1 < 2^J) && decide (u.2 < 2^(2*J))

theorem emb_unp (J : ℕ) (u : ℕ × ℕ) (h : Fits J u = true) : emb J (unp J u) = row u := by
  simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
  funext i
  have lo (hi : J ≤ i) : u.1.testBit i = false :=
    Nat.testBit_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right two_pos hi))
  by_cases h1 : i < J
  · simp [emb,unp,h1]
  · by_cases h2 : i < 2*J
    · have h3 : i-J < J := by omega
      have h4 : J+(i-J) = i := by omega
      simp only [emb,unp,h1,h2,h3,ite_true,ite_false,h4,row,lo (not_lt.mp h1)]
      cases u.2.testBit i <;> decide
    · have h3 : u.2.testBit i = false :=
        Nat.testBit_lt_two_pow (h.2.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp h2)))
      simp [emb,h1,h2,row,lo (not_lt.mp h1),h3,lift4]

theorem emb_injective (J : ℕ) {v w : ℕ → K} (hv : ∀ j, J ≤ j → v j = 0) (hw : ∀ j, J ≤ j → w j = 0)
    (h : emb J v = emb J w) : v = w := by
  funext j
  by_cases hj : j < J
  · refine Prod.ext ?_ ?_
    · have := congrFun h j
      simpa [emb,hj] using this
    · have := congrFun h (J+j)
      have h1 : ¬ J+j < J := by omega
      have h2 : J+j < 2*J := by omega
      have h3 : J+j-J = j := by omega
      simp only [emb,h1,h2,h3,ite_true,ite_false] at this
      exact dbl_injective this
  · rw [hv j (not_lt.mp hj),hw j (not_lt.mp hj)]

/-- Ohne die Schranke an u wäre die Aussage falsch: der Übertrag träfe den ℤ/2-Teil. -/
theorem unp_plus (J : ℕ) (u w : ℕ × ℕ) (hu : Fits J u = true) :
    unp J (plus u w) = unp J u + unp J w := by
  simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at hu
  funext j
  by_cases h : j < J
  · have hr := congrFun (row_plus u w) j
    have hz : u.1.testBit (J+j) = false :=
      Nat.testBit_lt_two_pow (hu.1.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right J j)))
    refine Prod.ext ?_ ?_
    · simpa [unp,h] using hr
    · simp only [unp,h,ite_true,Pi.add_apply,Prod.snd_add,plus,Nat.testBit_xor,Nat.testBit_and,hz,
        Bool.false_and,Bool.xor_false]
      cases u.2.testBit (J+j) <;> cases w.2.testBit (J+j) <;> decide
  · simp [unp,h]

/-! ### Auswertung von Formen in ganzen Zahlen -/

def b2 (n j : ℕ) : ℕ := (n.testBit j).toNat

def evX (J : ℕ) (u : ℕ × ℕ) (D : Form) : ℕ → ℕ
  | 0 => 0
  | j+1 => evX J u D j + ((b2 D.1.1 j + 2*b2 D.1.2 j) * (b2 u.1 j + 2*b2 u.2 j) +
      2*(b2 D.2 j * b2 u.2 (J+j)))
def evY (J : ℕ) (u : ℕ × ℕ) (D : Form) : ℕ → ℕ
  | 0 => 0
  | j+1 => evY J u D j + b2 D.1.1 j * b2 u.2 (J+j)

def toK (X Y : ℕ) : K := (lift4 (X.testBit 0) (X.testBit 1),ent2 (Y.testBit 0))

def evN (J : ℕ) (u : ℕ × ℕ) (D : Form) : K := toK (evX J u D J) (evY J u D J)

end Gruppen2048.Fifth
