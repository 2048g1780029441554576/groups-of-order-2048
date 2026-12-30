module

public import Gruppen2048.LayerOrbBlocks

/-! Die beiden kleinen Diagonalgruppen werden getrennt erfasst.
Jeder Eintrag besteht aus der Matrix und einem Konjugator zum Vertreter. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide Third.Support

structure Batch where
  head : Mat
  items : List (Mat × Mat)

def members (cs : List Batch) := cs.flatMap fun c => c.items.map Prod.fst

abbrev Batch.Valid (r : ℕ) (p : Mat → Prop) (b : Batch) : Prop :=
  GoodMatrix r b.head ∧ ∀ x ∈ b.items, GoodMatrix r x.1 ∧ GoodMatrix r x.2 ∧
    p x.2 ∧ comp x.1 x.2 = comp x.2 b.head

abbrev Diag (r : ℕ) (p : Mat → Prop) (cs : List Batch) :=
  distinct 262147 0 ((members cs).map Third.Support.key) = true ∧
    ∀ c ∈ cs, c.Valid r p

variable {r n : ℕ} {cs : List Batch} {p : Mat → Prop}

theorem Diag.nd (hc : Diag r p cs) : (members cs).Nodup :=
  List.Nodup.of_map _ (distinct_ok _ _ _ hc.1).1

theorem Diag.good (hc : Diag r p cs) : ∀ u ∈ members cs, GoodMatrix r u := by
  intro u hu
  obtain ⟨c,hc',hx⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
  exact ((hc.2 c hc').2 x hmem).1

theorem Diag.sum (hc : Diag r p cs) (f : First r → ℕ)
    (hf : ∀ x y u, p u → x * mat r u = mat r u * y → f x = f y) :
    ((members cs).map fun u => f (mat r u)).sum =
      (cs.map fun c => c.items.length * f (mat r c.head)).sum := by
  rw [members,List.map_flatMap,flat_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c h
  have hh := hc.2 c h
  rw [List.map_map]
  have he : c.items.map ((fun u => f (mat r u)) ∘ Prod.fst) =
      c.items.map (fun _ => f (mat r c.head)) := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨ha,hb,hp,hm⟩ := hh.2 x hx
    apply hf _ _ _ hp
    apply encodes_eq (comp_ok (enc ha) (enc hb))
    rw [hm]
    exact comp_ok (enc hb) (enc hh.1)
  rw [he]
  simp

abbrev Bottom (n : ℕ) (cs : List Batch) :=
  Diag n (fun _ => True) cs ∧ (members cs).length = frames n n

theorem Bottom.sum (h : Bottom n cs) (f : First n → ℕ)
    (hf : ∀ x y t, x * t = t * y → f x = f y) :
    (let := bases n; ∑ c : First n, f c) =
      (cs.map fun c => c.items.length * f (mat n c.head)).sum := by
  let := bases n
  let g (i : Fin (members cs).length) := mat n ((members cs).get i)
  have hg : Function.Injective g := by
    intro i j he
    have hu := enc (h.1.good _ ((members cs).get_mem i))
    change Encodes (g i) _ at hu
    rw [he] at hu
    exact (List.nodup_iff_injective_get.mp h.1.nd)
      (enc_inj hu (enc (h.1.good _ ((members cs).get_mem j))))
  have hb : Function.Bijective g := (Nat.bijective_iff_injective_and_card g).mpr
    ⟨hg,by rw [Nat.card_fin,h.2,basis_count]⟩
  rw [← h.1.sum f (fun x y u _ => hf x y (mat n u)),list_sum_fin]
  exact (Equiv.sum_comp (Equiv.ofBijective g hb) f).symm

abbrev Top (r : ℕ) (bs : List Batch) := Diag r (fun u => u ∈ members bs) bs

abbrev PairInfo := Mat × Mat × ℕ
def grid (bs cs : List Batch) : List PairInfo :=
  bs.flatMap fun b => cs.map fun c => (b.head,c.head,b.items.length * c.items.length)

variable {H : Subgroup (First (r+n))} [Finite H] {bs : List Batch}

theorem grid_sum (h : Front (r := r) (n := n) H (members bs)) (ha : Top r bs)
    (hc : Bottom n cs) (f : First (r+n) → ℕ) (hf : Invariant H f) :
    total H f = ((grid bs cs).map fun t =>
      t.2.2 * subtotal f (mat r t.1) (mat n t.2.1)).sum := by
  let := bases n
  rw [block_sum h ha.good ha.nd f,ha.sum (fun a => ∑ c : First n, subtotal f a c)
    (fun x y _ hu he => Finset.sum_congr rfl fun c _ => subtotal_left hf c (h.mem hu 1 0) he)]
  rw [grid,List.map_flatMap,flat_sum]
  apply congrArg List.sum
  refine List.map_congr_left fun b _ => ?_
  rw [hc.sum (subtotal f (mat r b.head))
    (fun _ _ z he => subtotal_right hf _ (h.one z 0) he),List.map_map]
  simp only [Function.comp_def,mul_assoc,List.sum_map_mul_left]

#print axioms grid_sum

end Gruppen2048.Binary.Fourth.Layer.Orb
