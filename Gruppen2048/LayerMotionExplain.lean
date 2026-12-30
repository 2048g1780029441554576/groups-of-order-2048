module

public import Gruppen2048.LayerMotionProject
public import Gruppen2048.LayerMotionFixed

/-! Ein Zeilennachweis aus einer gemeinsamen Rahmenprüfung und den Tests der konkreten Bewegung. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Fast

open Third Third.Pairing

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k}

open Third.Pairing.Fold Packed Probe Start

variable {m n l f : ℕ} {G : Grid d k m} {g : Layout d} {B : Bank n}
    {seed : Seed r} {tags : ℕ → List ℕ} {js : List ℕ}

def Prepared (G : Grid d k m) (g : Layout d) (B : Bank n) (seed : Seed r) (l : ℕ)
    (tags : ℕ → List ℕ) (js : List ℕ) : Prop :=
  ∃ (v : Vec n → Sheet r) (u : Vec n → Lower r) (w : Vec l →ₗ[F] Rest r),
    B.Good seed v ∧ (∀ x, Increment r (u x).val (v x)) ∧
    Function.Bijective (fun i => seed.start.indexOf (u i)) ∧ Function.Surjective w ∧
    (∀ q, G.flat (upper k g q) = unpack m q) ∧ G.Cert (J A.s 1 r.T r.C) js ∧
    ∀ x y : ℕ, ∃ p, seed.start.Offset (u (unpack n x)) (w (unpack l y)).val.1
      (w (unpack l y)).val.2.1 p ∧ G.flat p = unpack m (applyBits (tags x) y)

theorem prepare {s t : ℕ} {cs : Fin n → Column d e h k} {us : Fin l → Params d e h k}
    (a : BasisTest r (frees cs) (combine us) s t) {v : Vec n → Sheet r}
    (hg : B.Good seed v) (hi : ∀ x, Increment r (a.lowerAt x).val (v x))
    (hf : ∀ q, G.flat (upper k g q) = unpack m q) (hj : G.Cert (J A.s 1 r.T r.C) js)
    (q0 : Fin l → ℕ) (sl : Fin l → List ℕ)
    (ho : ∀ j, seed.start.Offset 0 (us j).1 (us j).2.1 (upper k g (q0 j)))
    (hl : ∀ j, (sl j).length = n)
    (he : ∀ j (i : Fin n) z, Table.entry (cs i) (us j) (G.slot z).1 (G.slot z).2 =
      unpack m (sl j)[i.val]! z) :
    Prepared G g B seed l (Table.tags q0 sl) js :=
  ⟨v,a.lowerAt,Table.restLin a,hg,hi,a.cells _,a.rest_onto,hf,hj,
    Table.realize a seed.start G (fun j => upper k g (q0 j)) sl ho q0 (fun j => hf _) hl he⟩

def agrees (c : Eval.Code) (m l : ℕ) (tags : ℕ → List ℕ) (b : Moves n)
    (ix : Bits f → Bits n) (ts perm : List ℕ) (i : Bits f) (j : Bits l) : Prop :=
  holds c (applyBits perm (catBits f i.val j.val)) = true ↔
    applyBits ts (applyBits (tags (ix i).val) j.val ^^^ (b (ix i)).2.q) % 2^m = 0

instance (c : Eval.Code) (m l : ℕ) (tags : ℕ → List ℕ) (b : Moves n)
    (ix : Bits f → Bits n) (ts perm : List ℕ) (i : Bits f) (j : Bits l) :
    Decidable (agrees c m l tags b ix ts perm i j) := by unfold agrees; infer_instance

theorem explain (hprep : Prepared G g B seed l tags js) (p : Sym r) (c : Eval.Code)
    {Q : First e} {Z : First h} {U : V k ≃* V k} {M : Mat}
    (hf : Fits M p.val Q Z U) (ha : A.Admits A (p.val,Q,Z))
    (hc : ∀ x z, lin U (r.C x z) = r.C (p.val x) (Z z))
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) p.val U)
    (b : Moves n) (ix : Bits f → Bits n) (ws ts perm : List ℕ)
    (hr : c.r = l) (hlen : c.cols.length = f + l)
    (hord : GoodMatrix c.cols.length perm) (hs : Eval.shape c.m c.rows c.cols.length = true)
    (hd : G.Cert (LinearMap.range (deltaTop p.val U)) ws)
    (hk : cutTest m c.m (js++ws) ts = true)
    (hix : indexTest b ix = true)
    (hb : ∀ x : Bits n, B.checks g M e h x.val (b x).1.val (b x).2 = true)
    (he : ∀ i j, agrees c m l tags b ix ts perm i j) : seed.start.Explains p c := by
  subst l
  obtain ⟨v,u,w,hg,hi,hL,hw,hu,hj,ho⟩ := hprep
  obtain ⟨hin,hco,hsh⟩ := fixed_cells hg hi hL hf ha hc ht hix hb
  obtain ⟨ord,hord'⟩ := ordering perm hlen hord
  let K := kernelAt r p U
  have hcut : Cut G K c.m ts := project (hj.join hd) hk
  refine seed.start.explains_by_offset p ht c (select u ix) w (shiftAt k g b ix) ord
    hin hco hw hsh hcut.dim ?_
  intro x
  obtain ⟨⟨i,j⟩,rfl⟩ := ord.symm.surjective x
  obtain ⟨y,rfl⟩ := (decode f).surjective i
  obtain ⟨z,rfl⟩ := (decode c.r).surjective j
  rw [ord.apply_symm_apply]
  dsimp only [select,shiftAt]
  rw [Equiv.symm_apply_apply]
  intro q hq
  obtain ⟨a,ha',hflat⟩ := ho (ix y).val z.val
  have hdif : q-a ∈ K := (show J A.s 1 r.T r.C ≤ K from le_sup_left) (hq.unique ha')
  let t := upper k g (b (ix y)).2.q
  have hv : q-t ∈ K ↔ a-t ∈ K := by
    rw [show q-t = (q-a)+(a-t) by abel]
    exact K.add_mem_iff_right hdif
  change Eval.Holds c (ord.symm (unpack f y.val, unpack c.r z.val)) ↔ q-t ∈ K
  rw [hv,hord',read_code c hs]
  apply (he y z).trans
  symm
  apply hcut.member
  rw [map_sub,hflat,hu,unpack_xor,sub_eq_add_neg,neg_eq_of_add_eq_zero_left (twice _)]

#print axioms explain

end Gruppen2048.Binary.Fourth.Layer.Fast
