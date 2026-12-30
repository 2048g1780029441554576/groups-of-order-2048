module
public import Gruppen2048.FlatVTag

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L
variable {i : Index}

def fromNum (i : Index) (n : ℕ) : i.N := ⟨elt n,decide (128 ≤ n)⟩
def packed (i : Index) (n : Fin 128) := fromNum i (n.val%32 + 64*(n.val/32))
def seed (m : ℕ) (t : Tag) := (m >>> (8*tid t)) % 256

theorem packed_eq (x : i.N) (h : x ∈ i.phi) : ∃ n, packed i n = x := by
  obtain ⟨⟨a⟩,s⟩ := x
  have he : ∀ a : Fin 128, a.val.testBit 5 = false → ∀ e : Bool,
      ∃ n : Fin 128, let k := n.val%32 + 64*(n.val/32)
                     k % 128 = a.val ∧ decide (128 ≤ k) = e := by decide +kernel
  obtain ⟨n,hk,hl⟩ := he a h s
  refine ⟨n,?_⟩
  have ht : (elt (n.val%32+64*(n.val/32)) : K i.old) = ⟨a⟩ := by
    exact congrArg K.mk (Fin.ext hk)
  rw [packed,fromNum,ht,hl]

def oneOK (u : Images i.N) (q : i.N) :=
  let f := u.read (i:=i)
  f u.Z*q = q*i.Z ∧ f u.B*q = q*i.b ∧ f u.H*q = q*i.H ∧ f q = q

instance (u : Images i.N) (q : i.N) : Decidable (oneOK u q) := by
  unfold oneOK;dsimp only;infer_instance

theorem one_iff (u : Images i.N) (h : u.Law i) (q : i.N) :
    oneOK u q ↔ (Lift.mk u q).OK := by
  have hb : u.read i.b = u.B := congrArg Images.B h.hom_view
  have hz : u.read i.Z = u.Z := congrArg Images.Z h.hom_view
  have hh : u.read i.H = u.H := congrArg Images.H h.hom_view
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨h,d,?_,?_,?_⟩ <;> simp only [Lift.go,hb,hz,hh] <;> assumption
  rintro ⟨_,d,⟨a,b,c⟩⟩
  simp only [Lift.go,hb,hz,hh] at a b c
  exact ⟨b,a,c,d⟩

def FaceMark (u : Images i.N) := (u.Z^2 * (i.Z^2)⁻¹)

def SeedTest (i : Index) (m : ℕ) (t : Tag) : Prop :=
  let u := face i t
  let k := seed m t
  if k = 0 then validFace i u → ∀ n : Fin 128, ¬ oneOK u (packed i n)
  else
    let q := fromNum i (k-1)
    validFace i u ∧ Index.odd q = false ∧ oneOK u q ∧
      (t.1.val%2 = 0 → (FaceMark u).flag = false ∧ 3 ≤ dep (FaceMark u).low)

instance (i : Index) (m : ℕ) (t : Tag) : Decidable (SeedTest i m t) := by
  unfold SeedTest;dsimp only;split <;> infer_instance

def SeedCheck (i : Index) (m : ℕ) := ∀ t : Tag, SeedTest i m t
instance (i : Index) (m : ℕ) : Decidable (SeedCheck i m) := by unfold SeedCheck;infer_instance

theorem SeedCheck.cover {m} (h : SeedCheck i m) {s : Step i.N}
    (hs : Normalized s.α) (hu : Mild s) (hq : s.q ∈ i.phi) :
    ∃ t, view s.α = face i t ∧ seed m t ≠ 0 := by
  obtain ⟨t,he⟩ := hs.tag hu
  refine ⟨t,he,fun hz => ?_⟩
  have hh := h t
  simp only [SeedTest,hz,↓reduceIte,← he] at hh
  obtain ⟨n,hn⟩ := packed_eq _ hq
  exact hh hs.valid n (by rw [hn];exact (one_iff _ (Images.view_law _) _).mpr (Lift.data_ok s))

theorem SeedCheck.sound {m} (h : SeedCheck i m) {t : Tag} (ht : seed m t ≠ 0) :
    let a : Lift i := ⟨face i t,fromNum i (seed m t - 1)⟩
    validFace i a.img ∧ a.q ∈ i.phi ∧ a.OK := by
  have hh := h t
  simp only [SeedTest,ht,↓reduceIte] at hh
  exact ⟨hh.1,hh.2.1,(one_iff _ (face_law hh.1) _).mp hh.2.2.1⟩
end Gruppen2048.Flat.V
