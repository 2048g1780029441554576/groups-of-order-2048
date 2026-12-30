module

public import Gruppen2048.CubicSmallFamily

/-! Avoid a list of reduced columns after each pivot by packing each
individual rectangular system into a single integer. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Small

open Pairing Wide Wide.Three Support

variable {d e n t h : ℕ} {s : Family d e} {ps : Places} {rs : List ℕ}

def quickValue (m : ℕ) (xs : List ℕ) : ℕ :=
  2 ^ (m - packGo (ones m xs.length) m (2^m) xs.length
    (packList m (xs.map fun x => x % 2^m)))

theorem quick_eq {m : ℕ} (hm : 0 < m) (xs : List ℕ) :
    quickValue m xs = linearValue m xs := by
  have hb : ∀ x ∈ xs.map (fun x => x % 2^m), x < 2^m := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have he := digits_pack hb
  rw [List.length_map] at he
  rw [quickValue, packGo_rank hm (le_refl _), he, linearValue, boundedRank, boundedRank,
    List.map_map]
  simp [Function.comp_def]

def Ticket.quick (R : Ticket) (d e h n : ℕ) (ps : Places) (rs : List ℕ)
    (L : List Charts.Chart) : ℕ :=
  (L.map fun p => if p.stable R.inverse then quickValue (h*n)
    (differences h n ps (transpose d R.move.pc) (p.candidate R.inverse) ++
      Charts.Chart.motion d e h n ps rs R.codes p) else 0).sum

def Certificate.quick (C : Certificate n t) (d e h : ℕ) (ps : Places)
    (L : List Charts.Chart) : ℕ :=
  C.average d fun a => a.quick d e h n ps C.rows L

theorem Certificate.fast (hp : GoodPlaces d n ps) (hd : d ≤ 6)
    {L : List Charts.Chart} (hc : Charts.complete t h L = true) (hm : 0 < h*n)
    (cs : List (Certificate n t)) (hg : (cs.all fun c => c.check d e ps) = true)
    {k : ℕ} (hk : (cs.map fun c => c.quick d e h ps L).sum = k) :
    Result hp e h (cs.map Certificate.rows) k := by
  apply Certificate.block hp hd hc cs hg
  simpa only [Certificate.quick, Ticket.quick, quick_eq hm, Certificate.value, Ticket.value] using hk

#print axioms Certificate.fast

end Gruppen2048.Binary.Third.Small
