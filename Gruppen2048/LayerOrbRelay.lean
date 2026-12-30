module

public import Gruppen2048.LayerOrbPattern
public import Gruppen2048.ExactTwo

/-! Die schon für Klasse 2 geprüften GL-Listen können bei beliebiger
Reihenfolge und mit anderen konjugierten Vertretern benutzt werden. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide Third.Support

structure Relay where
  src : Mat
  tgt : Mat
  via : Mat
  w : ℕ

def Relay.before (b : Relay) : Line := (b.src,b.w)
def Relay.after (b : Relay) : Line := (b.tgt,b.w)

abbrev Relay.Ok (n : ℕ) (b : Relay) :=
  GoodMatrix n b.src ∧ GoodMatrix n b.tgt ∧ GoodMatrix n b.via ∧
  comp b.src b.via = comp b.via b.tgt

abbrev SameRows (xs ys : List Line) :=
  xs.Nodup ∧ ys.Nodup ∧ (∀ x ∈ xs, x ∈ ys) ∧ (∀ y ∈ ys, y ∈ xs)

theorem SameRows.perm {xs ys : List Line} (h : SameRows xs ys) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup h.1 h.2.1).mpr fun x => ⟨h.2.2.1 x,h.2.2.2 x⟩

variable {r n : ℕ} {ls : List Line}

def Tail (n : ℕ) (ls : List Line) :=
  ∀ f : First n → ℕ, (∀ x y t, x*t = t*y → f x = f y) →
    (let := bases n; ∑ c : First n, f c) = (ls.map (value f)).sum

theorem relay {ms : List Mat} {ws : List ℕ} {zs : List Relay}
    (hc : ClassList (representatives n ms ws))
    (he : SameRows (ms.zip ws) (zs.map Relay.before))
    (hz : ∀ b ∈ zs, b.Ok n) (hl : zs.map Relay.after = ls) :
    Tail n ls := by
  let := bases n
  intro f hf
  have inv (x y : First n) (hx : IsConj x y) : f x = f y := by
    obtain ⟨t,rfl⟩ := isConj_iff.mp hx
    exact (hf _ _ t (by rw [inv_mul_cancel_right])).symm
  rw [hc.sum_eq f inv,representatives,List.map_map,← hl,List.map_map]
  have hp := he.perm.map (fun p => p.2 * f (decode n p.1))
  refine hp.sum_eq.trans ?_
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  obtain ⟨hs,ht,hv,hc⟩ := hz b hb
  dsimp only [Function.comp_apply,Relay.before,Relay.after,value]
  congr 1
  apply hf _ _ (mat n b.via)
  apply encodes_eq (comp_ok (decode_encodes hs) (enc hv))
  rw [hc]
  exact comp_ok (enc hv) (enc ht)

def pairs (bs : List Batch) (ls : List Line) : List PairInfo :=
  bs.flatMap fun b => ls.map fun c => (b.head,c.1,b.items.length * c.2)

theorem pattern_tail {bs : List Batch} {cs : List Line} {xs : List Chunk} (ha : Top r bs)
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

#print axioms relay
#print axioms pattern_tail

end Gruppen2048.Binary.Fourth.Layer.Orb
