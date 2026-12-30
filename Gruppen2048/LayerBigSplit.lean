module

public import Gruppen2048.LayerBigMask
public import Gruppen2048.LayerBigPacket

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d e r n m t h k : ℕ} {w : Wire} {l : Rays} {M M' N N' : List PQ}
  {cs : List (List ℕ)} {ps : Places} {z : Setup r n e t}

abbrev Clean (r n e : ℕ) (cs : List (List ℕ)) (M : List PQ) :=
  M.all (good (r+n) e cs) = true ∧ M.all (shortOk r n) = true

theorem Clean.append (ha : Clean r n e cs M) (hb : Clean r n e cs M') :
    Clean r n e cs (M ++ M') := by
  simp [Clean,List.all_append,ha.1,ha.2,hb.1,hb.2]

abbrev LocalOk (z : Setup r n e t) (m : ℕ) (ps : Places) :=
  z.x.Ok (r+n) m e ps ∧ shapeOk (r+n) (r+n) z.cs = true ∧
  crossOk (r+n) m ps z.x.rs z.cs = true ∧ upperOk r m ps z.x.rs = true

theorem finish_fast (ho : LocalOk z m ps) (hg : Clean r n e z.cs z.M)
    (hn : ascending ((z.M.map Prod.fst).map Third.Support.key) = true)
    (hb : z.x.src.2.2 ≤ z.M.length * (frames n n * 2^(r*n))) : FastOk z m ps :=
  ⟨ho.1,ho.2.1,ho.2.2.1,ho.2.2.2,hg.1,hg.2,List.Nodup.of_map _ (ascending_nodup hn),hb⟩

theorem combine_cert (ha : certifies d e h w l M N = true)
    (hb : certifies d e h w l M' N' = true) : certifies d e h w l (M ++ M') (N ++ N') = true := by
  simp only [certifies,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_append,Bool.or_eq_true] at *
  constructor
  · intro y hy
    rcases hy with hy|hy
    · obtain ⟨x,hx,hxy⟩ := ha.1 y hy
      exact ⟨x,.inl hx,hxy⟩
    · obtain ⟨x,hx,hxy⟩ := hb.1 y hy
      exact ⟨x,.inr hx,hxy⟩
  · intro x hx
    rcases hx with hx|hx
    · rcases ha.2 x hx with ht|⟨y,hy,hxy⟩
      · exact .inl ht
      · exact .inr ⟨y,.inl hy,hxy⟩
    · rcases hb.2 x hx with ht|⟨y,hy,hxy⟩
      · exact .inl ht
      · exact .inr ⟨y,.inr hy,hxy⟩

def firstCheck (z : Setup r n e t) (h k : ℕ) (x : Node r n) :=
  x.w.lower (r+n) e h z.cs &&
    Nat.ble (h + (r+n)*h + e*e) (x.dim + boundedRank t (z.masks.columns h x.w)) &&
    (x.caps.all fun v => v.1.ok (r+n) e h k z.cs x.w) &&
    (if x.dim < k then Nat.beq x.caps.length 0
     else if x.dim = k then Nat.beq x.caps.length 1
     else Scan k (grass x.dim k) x.active x.probes (x.caps.map Prod.fst |>.map Cap.w))

theorem one_check (z : Setup r n e t) (h k : ℕ) (x : Node r n)
    (ha : firstCheck z h k x = true)
    (hc : certifies (r+n) e h x.w z.l z.M x.active = true)
    (hs : x.caps.all (fun v => select r n h k v.1.w x.probes x.active v.2.cols) = true) :
    goodNodes z h k [x] = true := by
  simp only [firstCheck,Bool.and_eq_true] at ha
  simp only [goodNodes,List.all_cons,List.all_nil,Node.check,Node.item,Item.check,Item.topCheck,
    List.all_map,List.length_map,hc,hs,Bool.and_true,Bool.or_true,Bool.true_and,Bool.and_eq_true]
  exact ⟨ha.1,ha.2⟩

#print axioms finish_fast
#print axioms combine_cert
#print axioms one_check


end Gruppen2048.Binary.Fourth.Layer.Big
