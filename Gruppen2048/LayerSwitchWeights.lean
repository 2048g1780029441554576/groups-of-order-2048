module

public import Gruppen2048.LayerSwitchTotal
public import Gruppen2048.LayerTallSpan

/-! Ungemittelte Fixpunktzahlen und die gemeinsamen Lösungsmengen. -/
@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Switch
open Third Third.Pairing Orb Big

noncomputable def solutions (a : MarkData) :=
  a.classes.map (fun c => (c.parts.map System.solutions).sum)

def computed (a : MarkData) :=
  a.classes.map (fun c => (c.parts.map System.compute).sum)

theorem solution_check {a : MarkData} {n : ℕ} (ht : a.test n = true) :
    solutions a = computed a := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
  apply List.map_congr_left
  intro c hc
  change (c.parts.map System.solutions).sum = _
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  exact r.correct (List.all_eq_true.mp (List.all_eq_true.mp h c hc) r hr)

variable {d e h k m : ℕ} {ps : Places} {hp : GoodPlaces d m ps}

noncomputable def actual (r : Frame d e h k) (xs : List Tall.Item) :=
  (Tall.lines xs).map fun z => Tall.counts r (mat d z.1)

theorem actual_eq {r : Frame d e h k} {xs : List Tall.Item} (ht : Tall.Rated r xs)
    (hm : ∀ z ∈ Tall.lines xs, mat d z.1 ∈ stab r ∧ Encodes (mat d z.1) z.1) :
    actual r xs = xs.map (fun z => z.2.2) := by
  induction ht with
  | nil => rfl
  | @cons p v w xs h t ih =>
    obtain ⟨hp,he⟩ := hm (p,w) (List.mem_cons_self ..)
    have hv : Tall.counts r (mat d p) = v := by
      rw [Tall.counts,dite_eq_left hp]
      exact h ⟨_,hp⟩ he
    change Tall.counts r (mat d p) :: actual r xs = v :: _
    rw [hv,ih fun z hz => hm z (List.mem_cons_of_mem _ hz)]

theorem obtain_actual {p : Page hp e h k} (hs : Sound hp e p.keys)
    {i : ℕ} (hi : i < p.size) (r : Frame d e h k) (hr : p.frames hs ⟨i,hi⟩ = r)
    {xs : List Tall.Item} (ht : Tall.Rated r xs) (hl : p.cols[i]! = Tall.lines xs) :
    actual r xs = xs.map (fun z => z.2.2) := by
  apply actual_eq ht
  have w := (p.lines hs).2 ⟨i,hi⟩
  rw [hr] at w
  rw [← hl]
  exact w.mem

#print axioms solution_check
#print axioms obtain_actual
end Gruppen2048.Binary.Fourth.Layer.Switch
