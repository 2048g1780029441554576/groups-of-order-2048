module

public import Gruppen2048.ChainKeys
public import Gruppen2048.ExactTwo
public import Gruppen2048.CubicRouteMass

/-! # Auswertung: Stücke der Zellsumme und die Gesamtzahl -/

@[expose] public section

namespace Gruppen2048.Chain.Cell

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Binary.Third.Pairing
open Gruppen2048.Binary.Third.Pairing.Fold

variable {d m : ℕ}

/-- Die Zellsumme über k Paare ab Stelle n. -/
def piece (d m : ℕ) (ps : Places) (gs : List ℕ) (n k : ℕ) : ℕ :=
  let fs := coeffWords ps gs
  let us := fixedCodes d gs
  ((((linePairs d gs).drop n).take k).map fun p => (us.map fun mu => cell d m ps (tests d) gs fs p.1 p.2 mu).sum).sum

def rest (d m : ℕ) (ps : Places) (gs : List ℕ) (n : ℕ) : ℕ :=
  (((linePairs d gs).drop n).map fun p =>
    ((fixedCodes d gs).map fun mu => cell d m ps (tests d) gs (coeffWords ps gs) p.1 p.2 mu).sum).sum

theorem rest_step (ps : Places) (gs : List ℕ) (n k : ℕ) {v w : ℕ} (hv : piece d m ps gs n k = v)
    (hw : rest d m ps gs (n+k) = w) : rest d m ps gs n = v + w := by
  rw [← hv,← hw,rest,rest,piece,← List.drop_drop,← List.sum_append,← List.map_append,List.take_append_drop]

theorem rest_end (ps : Places) (gs : List ℕ) (n : ℕ) (h : (linePairs d gs).length ≤ n) : rest d m ps gs n = 0 := by
  rw [rest,List.drop_eq_nil_of_le h]; rfl

theorem turn_card : Nat.card (Turn 1) = 4 := by
  have e : Turn 1 ≃ Vec 1 × F :=
    { toFun := fun t => (t.x,t.s)
      invFun := fun z => ⟨1,z.1,z.2⟩
      left_inv := fun t => Turn.ext (first_one t.A).symm rfl rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_zmod,Nat.card_fun,Nat.card_zmod]
  simp


theorem row_ok {ps : Places} {xs gs : List ℕ} {v : ℕ} (hp : GoodPlaces d m ps) (hx : Encodes (decode d xs) xs)
    (hd : dualCheck d xs gs = true) (hv : rest d m ps gs 0 = v) : contribution 1 (decode d xs) = v := by
  rw [contribution_total _ hp (tests_cover d) (dualCheck_ok hx hd),← hv]
  rfl

/-- Die Gesamtzahl aus den Zellwerten aller Vertreter. -/
theorem fall_value {ms : List (List ℕ)} {ws vs : List ℕ} (hx : ClassList (representatives d ms ws))
    (hl : ms.length = vs.length) (hv : ∀ i : Fin ms.length, contribution 1 (decode d ms[i.val]!) = vs[i.val]!)
    {n : ℕ} (hn : ((ws.zip vs).map (fun t => t.1 * t.2)).sum = n * (frames d d * 4)) (h0 : 0 < frames d d) :
    Nat.card (FallTypes 0 d 1) = n := by
  have h := fall_burnside d 1 hx
  have hz := Route.mass_values (fun m : List ℕ => contribution 1 (decode d m)) ws hl hv
  have hr : ((representatives d ms ws).map (fun x => x.2 * contribution 1 x.1)).sum = ((ws.zip vs).map (fun t => t.1 * t.2)).sum := by
    unfold representatives
    rw [List.map_map]
    exact hz
  rw [hr,hn,turn_card] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

end Gruppen2048.Chain.Cell
