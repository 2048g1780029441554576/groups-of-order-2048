module

public import Gruppen2048.LayerRootSegment
public import Gruppen2048.LayerRootRank

/-! The kernel checks a list of lower and upper pairs in a single pass. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k n : ℕ} {s : Family d e} {cs : List (List ℕ)} {M : List PQ}
  {l : Rays} {m : Masks e d} {ts : Fin n → Sample} {q : Vec d → Vec e}

structure Context (s : Family d e) (cs : List (List ℕ)) (M : List PQ)
    (m : Masks e d) (ts : Fin n → Sample) (q : Vec d → Vec e) : Prop where
  cross : Table2 (crossMap s) cs
  moves : Action s M
  masks : m.Valid ts q
  quad : ∀ x, quad s x = q x

structure Item where
  w : Wire
  dim : ℕ
  caps : List Cap
  active : List PQ
  probes : Rays

def Item.topCheck {d e : ℕ} (x : Item) (h k : ℕ) (M : List PQ) (l : Rays) :=
  if x.dim < k then Nat.beq x.caps.length 0
  else if x.dim = k then Nat.beq x.caps.length 1
  else certifies d e h x.w l M x.active &&
    Scan k (grass x.dim k) x.active x.probes (x.caps.map Cap.w)

def Item.check (x : Item) (n h k : ℕ) (cs : List (List ℕ)) (M : List PQ) (m : Masks e d)
    (l : Rays) :=
  x.w.lower d e h cs &&
  Nat.ble (h + d*h + e*e) (x.dim + boundedRank n (m.columns h x.w)) &&
  (x.caps.all fun v => v.ok d e h k cs x.w) && x.topCheck (d := d) (e := e) h k M l

theorem upper_small {A : Datum d e h} {r : ℕ} (f : Fin r → Next A k)
    (hd : Module.finrank F (allowed A) ≤ n)
    (hv : if n < k then r = 0 else n = k ∧ r = 1) :
    Assembly (Orb.family f) (fun _ : Fin 1 => A) := by
  apply single
  · split at hv
    · exact Orb.Above.empty (lt_of_le_of_lt hd (by assumption))
    · obtain ⟨rfl,rfl⟩ := hv
      exact Orb.Above.of_dim (a := Orb.family f) 0 hd
  · intro i j _ _
    split at hv
    · omega
    · omega

noncomputable def pieceWith (cr : Table2 (crossMap s) cs) (hm : m.Valid ts q)
    (hq : ∀ v, quad s v = q v) (x : Item) (act : k < x.dim → Action s M)
    (hx : x.check n h k cs M m l = true) : Segment s h k :=
  let hc := (Bool.and_eq_true_iff.mp hx).1
  let hb := (Bool.and_eq_true_iff.mp hc).1
  let hw := (Bool.and_eq_true_iff.mp hb).1
  let A := x.w.dat cr hw
  let H := x.w.dat_fits cr hw
  let index (i : Fin (x.caps.map Cap.w).length) : Fin x.caps.length :=
    ⟨i.val,by simpa using i.isLt⟩
  let hv (i) := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ (x.caps.get_mem (index i))
  let f (i) := (x.caps.get (index i)).next (A := A) cr H (hv i)
  { size := (x.caps.map Cap.w).length
    height := 1
    rows := [x.w]
    len := rfl
    a := Orb.family f
    u := fun _ => A
    checked := by
      have hd : Module.finrank F (allowed A) ≤ x.dim :=
        rank hm H hq (Nat.ble_eq.mp (Bool.and_eq_true_iff.mp hb).2)
      have ht := (Bool.and_eq_true_iff.mp hx).2
      unfold Item.topCheck at ht
      split at ht
      · apply upper_small f hd
        simp [*,Nat.beq_eq.mp ht]
      · split at ht
        · apply upper_small f hd
          simp [*,Nat.beq_eq.mp ht]
        · obtain ⟨ha,hs⟩ := Bool.and_eq_true_iff.mp ht
          apply upper_scan (rows := x.caps.map Cap.w) f _ (Root.active (act (by omega)) H ha) hs hd
          intro i
          have hr : (x.caps.map Cap.w).get i = (x.caps.get (index i)).w := by simp [index]
          rw [hr]
          exact (x.caps.get (index i)).fits (A := A) cr H (hv i)
    fit := by intro i; fin_cases i; exact H
    source := fun _ => rfl }

noncomputable def piece (ctx : Context s cs M m ts q) (x : Item)
    (hx : x.check n h k cs M m l = true) : Segment s h k :=
  pieceWith ctx.cross ctx.masks ctx.quad x (fun _ => ctx.moves) hx

noncomputable def batch (ctx : Context s cs M m ts q) (l : Rays) (h k : ℕ) :
    (xs : List Item) → (xs.all fun x => x.check n h k cs M m l) = true → Segment s h k
  | [], _ => Segment.start s h k
  | x :: xs, hx => (piece ctx x (l := l) (h := h) (k := k)
      (Bool.and_eq_true_iff.mp hx).1).join
      (batch ctx l h k xs (Bool.and_eq_true_iff.mp hx).2)

#print axioms piece
#print axioms batch

end Gruppen2048.Binary.Fourth.Layer.Root
