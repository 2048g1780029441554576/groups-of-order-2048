module

public import Gruppen2048.LayerBigCosets

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Big

open Third Third.Pairing Third.Wide Third.Witness Third.Support Third.Moment Orb Root

set_option maxHeartbeats 1500000

variable {d e h k m t : ℕ} {A : Datum d e h} {w v : Wire} {l : Rays}
  {N M R : List PQ} {xs : List Mat} {b : Next A k} {cs : List (List ℕ)}

theorem Covers.front (hc : Covers A N) (hv : v.Fits b.T b.C)
    (ht : select d 0 h k v l N xs = true) :
    Front (r := d) (n := 0) (stab ⟨A,b⟩) xs := by
  simp only [select,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ht
  have eq (y : PQ) (hy : y ∈ N) : y.1.take d = y.1 :=
    List.take_of_length_le (hc.valid _ hy).p.1.le
  intro P
  constructor
  · intro hp
    have hl : Link ⟨A,b⟩ ⟨A,b⟩ P := hp
    obtain ⟨Q,Z,_,hg,_,_⟩ := hp
    obtain ⟨y,hy,rfl,hz⟩ := hc.all _ _ _ hg
    have he : v.tag k y.1 y.2 l = v.tag k (units d) (units h) l :=
      ((tag_eq (a := high ⟨A,b⟩) hv (hc.valid _ hy).p hz l).symm.trans
        (high_mark (b := b) (c := b) hg hl l).symm).trans
        (tag_eq (a := high ⟨A,b⟩) hv (units_ok _) (units_ok _) l)
    have hh := ht.1 y hy
    simp only [he,eq _ hy,Nat.add_zero,Nat.beq_refl,Bool.true_eq_false,false_or] at hh
    exact ⟨_,hh,fun _ => rfl⟩
  · rintro ⟨a,ha,hP⟩
    obtain ⟨y,hy,hxy,hy'⟩ := ht.2 a ha
    rw [eq _ hy] at hxy
    subst a
    have H : P = pick d y.1 := by
      ext z i
      exact congrFun (hP z) i
    rw [H]
    exact fixed_high hv (hc.valid y hy) hy'

theorem certified_covers (cr : Table2 (crossMap A.s) cs) (hw : w.Fits A.S A.B)
    (hm : M.all (good d e cs) = true) (hc : certifies d e h w l M N = true)
    (hn : ascending ((N.map Prod.fst).map Third.Support.key) = true)
    (hr : R.all (good d e cs) = true)
    (hi : (R.map fun x => w.tag h x.1 x.2 l).Nodup)
    (hp : 0 < R.length) (hb : Nat.card (Third.Wide.parent A.s) ≤ N.length * R.length) :
    Covers A N := by
  refine covers ?_ (List.Nodup.of_map _ (ascending_nodup hn)) ?_
  · intro y hy
    obtain ⟨x,hx,ht⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 _ hy)
    exact lift_ok hw (change_ok cr (List.all_eq_true.mp hm _ hx)) ht
  · have hh := lower_card_bound hw (fun x hx => change_ok cr (List.all_eq_true.mp hr x hx)) hi
    exact Nat.le_of_mul_le_mul_right (hh.trans hb) hp

structure Lineup (s : Family d e) (h k : ℕ) (ls : List Line) where
  a : Fin 1 → Frame d e h k
  done : Block a s
  listed : Listed a [ls]

noncomputable def lineup {s : Family d e} {n u : ℕ} {ms : Masks e d}
    {ts : Fin t → Sample} (cr : Table2 (crossMap s) cs)
    (hm : ms.Valid ts (quad s)) (hd : Module.finrank F (solveSpace s) ≤ n)
    (hw : w.lower d e h cs = true)
    (hb : h + d*h + e*e ≤ u + boundedRank t (ms.columns h w))
    (cap : Cap) (hv : cap.ok d e h k cs w = true) (x : Shape d 0)
    (hc : Covers (w.dat cr hw) N) (hs : Scan k (grass u k) N l [cap.w] = true)
    (ht : select d 0 h k cap.w l N x.cols = true) {probes : Rays}
    (hr : R.all (good d e cs) = true) (hp : grass n h ≤ (tags h R probes w).length) :
    Lineup s h k x.lines := by
  let A := w.dat cr hw
  have H := w.dat_fits cr hw
  let b := cap.next (A := A) cr H hv
  have hf := cap.fits (A := A) cr H hv
  have hdim := Root.rank hm H (fun _ => rfl) hb
  have hu : Assembly (Orb.family (fun _ : Fin 1 => b)) (fun _ : Fin 1 => A) := by
    refine upper_scan (rows := [cap.w]) (fun _ => b) ?_ hc.active hs hdim
    intro i
    fin_cases i
    exact hf
  have hh : Packet s probes (fun _ => 0) 0 1 (tags h R probes w).length
      (Orb.family (fun _ : Fin 1 => b)) :=
    Packet.atom (fun y hy => change_ok cr (List.all_eq_true.mp hr y hy)) rfl H hu rfl
  refine ⟨_,hh.block hd hp,rfl,?_⟩
  intro i
  fin_cases i
  exact x.ok _ (hc.front hf ht)

#print axioms certified_covers
#print axioms lineup


end Gruppen2048.Binary.Fourth.Layer.Big
