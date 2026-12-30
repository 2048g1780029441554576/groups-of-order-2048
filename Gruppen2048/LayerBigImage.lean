module

public import Gruppen2048.LayerBigBitmap

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d r n e h k m b v t i j : ℕ} {s : Family d e} {q l : Rays} {f g : ℕ → ℕ}
  {a : Fin n → Frame d e h k} {ps : Places}

theorem truncate_packet (ha : Packet s l f i j b a) (hm : m ≤ b) :
    Packet s l f i j m a := by
  obtain ⟨V,hv,hV⟩ := ha.planes
  exact ⟨ha.le,ha.sep,ha.eq,ha.atFrame,V ∘ Fin.castLE hm,hv.comp (Fin.castLE_injective hm),
    fun _ => hV _⟩

theorem single_rated {y : ℕ} (hp : GoodPlaces (r+n) m ps) (z : Setup r n e t)
    (hz : z.Ok m ps) (h k : ℕ) (x : Node r n) (hx : goodNodes z h k [x] = true)
    (f : ℕ → ℕ) (i : ℕ) (hm : Bitmap h x.w z.l g z.M b v)
    (hb : (List.range y).all (fun u => b.testBit u) = true) (hv : f v = i) :
    Rated (pieceAt hp z hz h k [x] hx) f i (i+1) y := by
  intro hf
  let ctx := (z.prepare hp hz hf).2.2.2
  have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hx).1).1).1
  have hw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hc).1).1).1
  have hi : f (largest (tags h z.M z.l x.w)) = i := by rw [hm.largest_tag,hv]
  have hh : Packet (z.fam hp hz) z.l f i (i+1) (tags h z.M z.l x.w).length
      (Root.piece ctx (h := h) (k := k) (l := z.l) x.item hc).a :=
    Packet.one ctx.moves (A := x.w.dat ctx.cross hw) rfl (x.w.dat_fits ctx.cross hw)
      (Root.piece ctx (h := h) (k := k) (l := z.l) x.item hc).checked hi
  exact (truncate_packet hh (hm.lower hb)).join (Packet.zero (z.fam hp hz) z.l f (i+1))

#print axioms single_rated


end Gruppen2048.Binary.Fourth.Layer.Big
