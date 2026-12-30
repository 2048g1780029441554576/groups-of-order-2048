module
public import Gruppen2048.ShortMarkRank
public import Gruppen2048.ShortNextRankFull

/-! Die beiden Bitreihen in Kurzkoordinaten erkennen exakt P₃ = A. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC Ext Descent State Gruppen2048.Fifth.Sym ShortNextForms
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
variable {Q A : Type} [Group Q] [AddCommGroup A] {E : Md A} {O : Op A} {N : Act}
  {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs cs : List ℕ}
  {J m : ℕ} {UP UB : List UC} {D : Dat} {μ ν : A →+ ZMod 2}
  {L : ℕ} {UA : List UC}

def independent (L : ℕ) (RM RV : List ℕ) (b : ℕ) : Bool :=
  let v := mkv RM (b,0) % 2^L
  let w := mkv RV (b,0) % 2^L
  (!Nat.beq v 0) && (!Nat.beq w 0) && (!Nat.beq v w)

theorem rank_ok (S : Sp E O N φ rs xs gs J m UP UB D) (T : ShortNextRank.Flags φ μ ν)
    (H : Checks rs gs cs J L UA) (B : ShortNextRank.Base xs (last xs cs))
    {pm pn : ℕ} (hpm : Reads E μ pm) (hpn : Reads E ν pn)
    {mb RM RV : List ℕ} (hl : mb.length = D.zs.length)
    (h : rawOk N J L L pm pn UA D.zs mb RM RV = true)
    {f : ℕ → cocycles φ} (hf : Sym.Basis E φ rs xs J D.zs f) (u : Vec) :
    let f0 := ∑ j ∈ Finset.range D.zs.length, (row u j).val • f j
    series (Ext f0) 3 = (proj f0).ker ↔ independent L RM RV (mkv mb u) = true := by
  dsimp only
  set f0 := ∑ j ∈ Finset.range D.zs.length, (row u j).val • f j
  set Ds := (probes rs gs cs).map Sym.diff with hDs
  have hlen : Ds.length = L := by rw [hDs,List.length_map,H.len]
  have h1 := lift_list S.fits (hf.value S (row u)) Ds
  rw [hlen,H.ua] at h1
  have hbit (η : A →+ ZMod 2) (p : ℕ) (hp : Reads E η p) (k : ℕ) (hk : k < (probes rs gs cs).length) :
      η (Sym.ev O J (tl rs xs f0) (Sym.diff (probes rs gs cs)[k])) = ∑ j ∈ Finset.range D.zs.length, psi (row u j) *
        mbit ((comb (acols N L UA) (D.zs.getD j (0,0)).1 (D.zs.getD j (0,0)).2).1 >>> (L*p)) k := by
    have h2 := h1 k (H.len ▸ hk)
    have h3 : Sym.listVal O J (tl rs xs f0) Ds k = Sym.ev O J (tl rs xs f0) (Sym.diff (probes rs gs cs)[k]) := by
      simp [Sym.listVal,hDs,hk]
    rw [← h3,← h2,hp.2,lin_lin,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    have : ∀ a b : Bool, psi (lift4 a b) = if a then (1 : ZMod 2) else 0 := by decide +kernel
    simp only [mbit,Nat.testBit_shiftRight]
    exact this _ _
  simp only [rawOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at h
  have hmod {a b n k : ℕ} (hab : a % 2^n = b % 2^n) (hk : k < n) : mbit a k = mbit b k := by
    have := congrArg (fun z => z.testBit k) hab
    simp only [Nat.testBit_mod_two_pow,hk,decide_true,Bool.true_and] at this
    simp only [mbit,this]
  have hm (k : ℕ) (hk : k < (probes rs gs cs).length) :
      μ (Sym.ev O J (tl rs xs f0) (Sym.diff (probes rs gs cs)[k])) = mbit (mkv RM (mkv mb u,0)) k := by
    rw [hbit μ pm hpm k hk,mkv_comp,hl]
    exact Finset.sum_congr rfl fun j hj => by rw [hmod (h j (Finset.mem_range.mp hj)).1 (H.len ▸ hk)]
  have hn (k : ℕ) (hk : k < (probes rs gs cs).length) :
      ν (Sym.ev O J (tl rs xs f0) (Sym.diff (probes rs gs cs)[k])) = mbit (mkv RV (mkv mb u,0)) k := by
    rw [hbit ν pn hpn k hk,mkv_comp,hl]
    exact Finset.sum_congr rfl fun j hj => by rw [hmod (h j (Finset.mem_range.mp hj)).2 (H.len ▸ hk)]
  have hz (k : ℕ) (hk : k < (probes rs gs cs).length) :
      (0 : A →+ ZMod 2) (Sym.ev O J (tl rs xs f0) (Sym.diff (probes rs gs cs)[k])) = mbit 0 k := by
    simp [mbit]
  have h0 : ShortNextRank.mark f0 xs (last xs cs) 0 = 0 := ShortNextRank.encode_zero _ _
  have hx := equal_raw S.frame f0 H _ _ hm hz
  have hy := equal_raw S.frame f0 H _ _ hn hz
  rw [h0,Nat.zero_mod] at hx hy
  rw [ShortNextRank.exact_iff B T,ShortNextRank.Independent]
  simp only [ne_eq,hx,hy,equal_raw S.frame f0 H _ _ hm hn,independent,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,Nat.beq_eq,and_assoc]

#print axioms rank_ok
end Gruppen2048.Fifth.ShortMark
