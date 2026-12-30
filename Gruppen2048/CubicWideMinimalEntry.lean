module

public import Gruppen2048.CubicWideMinimalTable

/-! A parent certificate combines the stabilizer chain, a universal
solution basis and the number of minimal solution planes. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Minimal

open Pairing Support Witness Moment

structure Entry where
  row : Row
  data : Codes
  count : ℕ

namespace Entry

variable {d m r : ℕ} {ps : Places}

def orbit (d : ℕ) (u : Entry) := framesCalc d d / u.row.stab

def mass (d : ℕ) (u : Entry) := u.orbit d * (u.count * framesCalc 2 2)

def valid (d r m : ℕ) (ps : Places) (T : Tables) (u : Entry) : Bool :=
  checkRow d m r T u.row &&
  tableOk d r u.row.dim m ps T.s u.row.rs u.data u.count &&
  Nat.blt 0 u.count && Nat.beq (u.orbit d * u.row.stab) (framesCalc d d)

theorem sound (hp : GoodPlaces d m ps) (hd : d ≤ 6) {u : Entry}
    (hu : valid d r m ps (tables d ps) u = true) :
    ∃ s : Family d r, SolveRows hp s u.row.rs ∧ Nat.card (parent s) ≤ u.row.stab ∧
      cubes s = u.row.sig ∧ u.count ≤ Nat.card (MinimalPlanes s 2) ∧
      0 < u.count ∧ u.orbit d * u.row.stab = frames d d := by
  simp only [valid,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hu
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := hu
  obtain ⟨s,hs,hb,_,hc,_⟩ := checkRow_sound hp hd h1
  exact ⟨s,hs,hb,hc,table_sound hp hs h2,h3,h4.trans (framesCalc_eq d d)⟩

end Entry

end Gruppen2048.Binary.Third.Wide.Minimal
