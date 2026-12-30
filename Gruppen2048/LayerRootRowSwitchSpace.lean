module

public import Gruppen2048.LayerRootBatch
public import Gruppen2048.LayerSwitchMark

/-! A full cubic basis realizes every scalar tensor on its parent.
The code records the three action rows followed by the square row. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space

open Third Third.Pairing Third.Support Orb Switch

variable {h : ℕ} (A : Datum 3 4 h)

theorem row_full (hs : Module.finrank F (solveSpace A.s) = h) :
    LinearMap.range (Tensor.row A) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  exact (Tensor.row_rank A).trans hs.symm

noncomputable def allTensors (hs : Module.finrank F (solveSpace A.s) = h) :
    Next A 1 ≃ {m : Tensor A.s // m.good} :=
  (Tensor.equivalence A).trans (Equiv.subtypeEquivRight (fun _ => by
    rw [row_full A hs]
    simp))

def rays (h : ℕ) : Root.Rays :=
  ([1,2,4] : List ℕ).flatMap (fun x => (List.range h).map fun i => (0,x,2^i)) ++
    (List.range h).map fun i => (2^i,0,0)

def bit (u : Scalars 3 h) (r : Root.Ray) :=
  if r.1 = 0 then u.2 (unpack 3 r.2.1) (unpack h r.2.2) 0
  else u.1 (unpack h r.1) 0

def read (w : Root.Wire) (r : Root.Ray) :=
  if r.1 = 0 then bil2 w.act r.2.1 r.2.2 else applyBits w.sq r.1

def encode (h : ℕ) (v : Root.Cap) :=
  Binary.pack (fun r => decide (unpack 1 (read v.w r) 0 = 1)) (rays h)

def code : ↥(allowed A) →ₗ[F] Vec (rays h).length where
  toFun x i := bit x.val.1 ((rays h).get i)
  map_add' x y := by
    funext i
    simp only [bit,Pi.add_apply,Submodule.coe_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply]
    split <;> rfl
  map_smul' c x := by
    funext i
    simp only [bit,Pi.smul_apply,Submodule.coe_smul,Prod.smul_fst,Prod.smul_snd,
      LinearMap.smul_apply,RingHom.id_apply]
    split <;> rfl

def member (x : Next A 1) : allowed A :=
  ⟨((x.T,x.C),x.D),x.laws⟩

theorem code_eq (x : Next A 1) {v : Root.Cap} (hfit : v.w.Fits x.T x.C) :
    code A (member A x) = unpack (rays h).length (encode h v) := by
  funext i
  have he (r : Root.Ray) : bit (x.T,x.C) r = unpack 1 (read v.w r) 0 := by
    simp only [bit,read]
    split
    · rw [hfit.act.apply]
    · rw [hfit.sq.apply]
  change bit (x.T,x.C) ((rays h).get i) = _
  rw [he,encode]
  conv_rhs => rw [unpack,pack_bit _ i.isLt]
  rw [List.get_eq_getElem,getElem!_pos (rays h) i.val i.isLt]
  rcases scalar_cases (unpack 1 (read v.w (rays h)[i.val]) 0) with ha|ha <;> simp [ha]

def columns (h : ℕ) (vs : List Root.Cap) := vs.map (encode h)

variable {A} {u : Root.Wire} {cs : List (List ℕ)} {vs : List Root.Cap}

theorem contained (hc : Table2 (crossMap A.s) cs) (hu : u.Fits A.S A.B)
    (hv : (vs.all fun v => v.ok 3 4 h 1 cs u) = true) :
    Submodule.span F (Pairing.values (rays h).length (columns h vs)) ≤
      LinearMap.range (code A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hz
  have ok := List.all_eq_true.mp hv v hv'
  exact ⟨_,code_eq A (v.next hc hu ok) (v.fits hc hu ok)⟩

theorem complete (hc : Table2 (crossMap A.s) cs) (hu : u.Fits A.S A.B)
    (hv : (vs.all fun v => v.ok 3 4 h 1 cs u) = true)
    (hd : Module.finrank F (allowed A) ≤ boundedRank (rays h).length (columns h vs)) :
    LinearMap.range (code A) = Submodule.span F (Pairing.values (rays h).length (columns h vs)) ∧
      Function.Injective (code A) := by
  have hl := contained hc hu hv
  rw [boundedRank_eq] at hd
  let _ := Module.addCommMonoidToAddCommGroup F (M := ↥(allowed A))
  have he := LinearMap.finrank_range_add_finrank_ker (code A)
  have hh := Submodule.finrank_mono hl
  constructor
  · exact (Submodule.eq_of_le_of_finrank_le hl (by omega)).symm
  · apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    omega

#print axioms row_full
#print axioms allTensors
#print axioms complete

end Gruppen2048.Binary.Fourth.Layer.Root3431.Fold.Space
