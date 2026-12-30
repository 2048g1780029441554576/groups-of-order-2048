module

public import Gruppen2048.LayerOrbRelay
public import Gruppen2048.LayerOrbSmall

/-! Class tables with exact keys, including the groups that collide modulo 262147. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Support Orb

structure Shape (r n : ℕ) where
  cols : List Mat
  lines : List Line
  ok : Pattern r n cols lines

variable {r n d : ℕ} {bs : List Batch} {ls : List Line}

abbrev Unique (r : ℕ) (bs : List Batch) :=
  ((members bs).map Third.Support.key).Nodup ∧ ∀ b ∈ bs, b.Valid r (fun x => x ∈ members bs)

theorem Unique.nd (hc : Unique r bs) : (members bs).Nodup := List.Nodup.of_map _ hc.1

theorem Unique.good (hc : Unique r bs) : ∀ u ∈ members bs, GoodMatrix r u := by
  intro u hu
  obtain ⟨c,hc',hx⟩ := List.mem_flatMap.mp hu
  obtain ⟨x,hmem,rfl⟩ := List.mem_map.mp hx
  exact ((hc.2 c hc').2 x hmem).1

theorem Unique.sum (hc : Unique r bs) (f : First r → ℕ)
    (hf : ∀ x y u, u ∈ members bs → x * mat r u = mat r u * y → f x = f y) :
    ((members bs).map fun u => f (mat r u)).sum =
      (bs.map fun c => c.items.length * f (mat r c.head)).sum := by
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

theorem free_tail {bs : List Batch} {cs : List Line} {xs : List Chunk} (ha : Unique r bs)
    (hc : Tail n cs) (he : xs.map Chunk.pair = pairs bs cs)
    (hv : ∀ x ∈ xs, x.pair.1 ∈ members bs ∧ x.Valid r n (members bs))
    (hl : xs.flatMap (Chunk.lines r n) = ls) :
    Pattern r n (members bs) ls := by
  subst ls
  intro H _ h
  refine ⟨chunk_mem h hv,?_⟩
  intro f hf
  let := bases n
  have hp : total H f = ((pairs bs cs).map fun t =>
      t.2.2 * subtotal f (mat r t.1) (mat n t.2.1)).sum := by
    rw [block_sum h ha.good ha.nd f,ha.sum (fun a => ∑ c : First n, subtotal f a c)
      (fun x y _ hu he => Finset.sum_congr rfl fun c _ => subtotal_left hf c (h.mem hu 1 0) he)]
    rw [pairs,List.map_flatMap,flat_sum]
    apply congrArg List.sum
    refine List.map_congr_left fun b _ => ?_
    rw [hc (subtotal f (mat r b.head))
      (fun _ _ z he => subtotal_right hf _ (h.one z 0) he),List.map_map]
    simp only [Function.comp_def,mul_assoc,List.sum_map_mul_left]
    rfl
  rw [hp,← he,List.map_map,List.map_flatMap,flat_sum]
  exact congrArg List.sum (List.map_congr_left fun u hu => Chunk.sum h hf ha.good (hv u hu).2)


structure Table (d : ℕ) where
  data : List Batch
  ok : Unique d data ∧ ∀ b ∈ data, b.head ∈ members data

def Table.cols (x : Table d) := members x.data
def Table.lines (x : Table d) : List Line := x.data.map fun b => (b.head,b.items.length)

theorem Table.valid (x : Table d) {H : Subgroup (First d)} [Finite H] (hx : Orb.Exact H x.cols) :
    ValidRows H x.lines := by
  let := Fintype.ofFinite H
  have ht := x.ok.1
  have hm (p) (hp : p ∈ x.cols) : mat d p ∈ H := (hx _).mpr ⟨p,hp,enc (ht.good _ hp)⟩
  constructor
  · intro l hl
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
    exact ⟨hm _ (x.ok.2 _ hb),enc (ht.good _ (x.ok.2 _ hb))⟩
  intro f hf
  let g (i : Fin x.cols.length) : H := ⟨mat d (x.cols.get i),hm _ (x.cols.get_mem i)⟩
  have hb : Function.Bijective g := by
    constructor
    · intro i j he
      have hh := enc (ht.good _ (x.cols.get_mem i))
      change Encodes (g i).val _ at hh
      rw [he] at hh
      exact List.nodup_iff_injective_get.mp ht.nd (enc_inj hh (enc (ht.good _ (x.cols.get_mem j))))
    · intro z
      obtain ⟨p,hp,he⟩ := (hx z.val).mp z.property
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨i,Subtype.ext (pick_eq he)⟩
  have he : total H f = (x.cols.map fun u => f (mat d u)).sum := by
    rw [list_sum_fin]
    exact (Equiv.sum_comp (Equiv.ofBijective g hb) (fun u => f u.val)).symm
  rw [he,cols,ht.sum f (fun a b t hu => hf a b _ (hm t hu)),lines,List.map_map]
  rfl


def small (x : Table d) : Shape d 0 where
  cols := x.cols
  lines := x.lines
  ok := by
    intro H _ hf
    apply x.valid
    intro P
    rw [hf]
    constructor
    · rintro ⟨p,hp,he⟩
      have hh : P = mat d p := by
        ext v i
        exact congrFun (he v) i
      exact ⟨p,hp,hh.symm ▸ enc (x.ok.1.good _ hp)⟩
    · rintro ⟨p,hp,he⟩
      refine ⟨p,hp,?_⟩
      rw [← pick_eq he]
      intro v
      rfl

#print axioms small
#print axioms free_tail

end Gruppen2048.Binary.Fourth.Layer.Big
