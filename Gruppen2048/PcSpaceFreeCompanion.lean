module

public import Gruppen2048.PcSpaceFreeTriple

/-! Die drei zyklischen Blöcke der Dimension drei. Für die beiden
irreduziblen Polynome durchläuft ein Startvektor unter dem Basiswechsel
alle sieben Summen. Beim Block der Ordnung vier entscheidet die Summe
aus erstem und drittem Vektor über die Freiheit im Quotienten. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {d : ℕ}

private theorem first_only (g : BasisChange d) (P : Vec d → Vec d → Vec d → Prop) :
    triples (fun x y z => P x y z ∧ g x = y ∧ g y = z) =
    singles (fun x => P x (g x) (g (g x))) := by
  unfold triples singles
  apply Nat.card_congr
  refine ⟨?_, fun x => ⟨(x.1, g x.1, g (g x.1)), x.2, rfl, rfl⟩, ?_, ?_⟩
  · intro u
    refine ⟨u.1.1, ?_⟩
    dsimp only
    rw [u.2.2.1, u.2.2.2]
    exact u.2.1
  · intro u
    exact Subtype.ext (Prod.ext rfl (Prod.ext u.2.2.1
      ((congrArg g u.2.2.1).trans u.2.2.2)))
  · intro x
    rfl

private theorem restricted (K : Plane d) (g : BasisChange d)
    (r : Vec d → Vec d → Vec d → Vec d) (p : List Bool) (bad : Vec d → Prop)
    (ht : triples (fun x y z => g x = y ∧ g y = z ∧ g z = r x y z) = solutions g p)
    (hf : ∀ x y z : Vec d, g x = y → g y = z → g z = r x y z →
      (FreeTriple K x y z ↔ ¬ bad x)) :
    triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = z ∧ g z = r x y z) =
      solutions g p - singles (fun x => g (g (g x)) = r x (g x) (g (g x)) ∧ bad x) := by
  let P := fun x y z : Vec d => g z = r x y z
  have he : singles (fun x => P x (g x) (g (g x))) = solutions g p := by
    rw [← first_only g P, ← ht]
    apply congrArg triples
    funext x y z
    exact propext ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩, fun h => ⟨h.2.2,h.1,h.2.1⟩⟩
  rw [← he, freePair_singles_split _ bad, Nat.add_sub_cancel_left,
    ← first_only g (fun x y z => P x y z ∧ ¬ bad x)]
  apply congrArg triples
  funext x y z
  apply propext
  constructor
  · rintro ⟨h,hx,hy,hz⟩
    exact ⟨⟨hz, (hf x y z hx hy hz).mp h⟩, hx, hy⟩
  · rintro ⟨⟨hz,h⟩,hx,hy⟩
    exact ⟨(hf x y z hx hy hz).mpr h, hx, hy, hz⟩

private theorem cancel_double (v : Vec d) : v + v = 0 :=
  funext fun i => (by decide : ∀ a : F, a + a = 0) (v i)

variable (K : Plane d) (g : BasisChange d) (hp : ∀ x : Vec d, x ∈ K ↔ g x ∈ K)
include hp

theorem free_triples_three :
    triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = z ∧ g z = x + y) =
      solutions g [true,true,false] -
        singles (fun x => g (g (g x)) = x + g x ∧ x ∈ K) := by
  apply restricted K g (fun x y _ => x + y) _ (fun x => x ∈ K) (triples_three g)
  intro x y z hx hy hz
  refine ⟨fun h => h.1.1, fun h => ?_⟩
  have move := fun {v : Vec d} (a : v ∉ K) => freeCycle_image_not_mem K g hp a
  have a := move h
  rw [hx] at a
  have b := move a
  rw [hy] at b
  have c := move b
  rw [hz] at c
  have f := move c
  rw [map_add, hx, hy] at f
  have t := move f
  rw [map_add, hy, hz, add_comm z] at t
  have s := move t
  rw [map_add, map_add, hx, hy, hz, add_comm (y + z), add_assoc x,
    ← add_assoc y, cancel_double, zero_add] at s
  exact ⟨⟨h, a, c⟩, b, s, f, t⟩

theorem free_triples_five :
    triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = z ∧ g z = x + z) =
      solutions g [true,false,true] -
        singles (fun x => g (g (g x)) = x + g (g x) ∧ x ∈ K) := by
  apply restricted K g (fun x _ z => x + z) _ (fun x => x ∈ K) (triples_five g)
  intro x y z hx hy hz
  refine ⟨fun h => h.1.1, fun h => ?_⟩
  have move := fun {v : Vec d} (a : v ∉ K) => freeCycle_image_not_mem K g hp a
  have a := move h
  rw [hx] at a
  have b := move a
  rw [hy] at b
  have s := move b
  rw [hz] at s
  have t := move s
  rw [map_add, hx, hz, ← add_assoc, add_comm y] at t
  have c := move t
  rw [map_add, map_add, hx, hy, hz, add_comm (y + z), add_assoc x,
    add_left_comm z, cancel_double, add_zero] at c
  have f := move c
  rw [map_add, hx, hy] at f
  exact ⟨⟨h, a, c⟩, b, s, f, t⟩

theorem free_triples_seven :
    triples (fun x y z => FreeTriple K x y z ∧ g x = y ∧ g y = z ∧ g z = x + y + z) =
      solutions g [true,true,true] -
        singles (fun x => g (g (g x)) = x + g x + g (g x) ∧ x + g (g x) ∈ K) := by
  apply restricted K g (fun x y z => x + y + z) _ (fun x => x + g (g x) ∈ K)
    (triples_seven g)
  intro x y z hx hy hz
  rw [hx, hy]
  refine ⟨fun h => h.2.2.1, fun h => ?_⟩
  have ha := hp x
  have hb := hp y
  have ht := hp z
  have hf := hp (x + y)
  rw [hx] at ha
  rw [hy] at hb
  rw [hz] at ht
  rw [map_add, hx, hy] at hf
  have a : x ∉ K := fun u => h (K.add_mem u (hb.mp (ha.mp u)))
  have b := mt ha.mpr a
  have c := mt hb.mpr b
  have f : x + y ∉ K := by
    intro u
    have w := K.add_mem u (hf.mp u)
    rw [add_assoc x, ← add_assoc y, cancel_double, zero_add] at w
    exact h w
  exact ⟨⟨a,b,f⟩,c,h,mt hf.mpr f,mt ht.mpr c⟩

end Gruppen2048.Binary.Space
