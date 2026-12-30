module

public import Gruppen2048.CubicWideTestLift

/-! Four sample values and their pair sums suffice to recognize every
active change. The last check tests the determined value at every point. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Diagonal

open Pairing

abbrev Bits (r : ℕ) := Fin (2^r)
variable {r n : ℕ} {I : Type}

def add (x y : Bits r) : Bits r := ⟨x.val ^^^ y.val,Nat.xor_lt_two_pow x.isLt y.isLt⟩

abbrev rel (t : ℕ) (qs : List ℕ) (x y : Bits r) :=
  applyBits qs ((t >>> (2*x.val)) % 4) = (t >>> (2*y.val)) % 4

abbrev Samples (t : ℕ) (as : I → List ℕ) (qs : List ℕ) (b c d e : Bits r) : Prop :=
  ∀ B : Bits r, rel t qs b B →
  ∀ C : Bits r, rel t qs c C → rel t qs (add b c) (add B C) →
  ∀ D : Bits r, rel t qs d D → rel t qs (add b d) (add B D) → rel t qs (add c d) (add C D) →
  ∀ E : Bits r, rel t qs e E → rel t qs (add b e) (add B E) → rel t qs (add c e) (add C E) →
    rel t qs (add d e) (add D E) →
  ∃ i : I, ∀ x y : Bits r, rel t qs x y → rel t qs (add x b) (add y B) →
    rel t qs (add x c) (add y C) → rel t qs (add x d) (add y D) →
    rel t qs (add x e) (add y E) → applyBits (as i) x = y.val

def front (r n : ℕ) : Vec (r+n) →ₗ[F] Vec r :=
  (LinearMap.fst F _ _).comp (Three.coords r n).toLinearMap

abbrev Table (p : Factors r) (t : ℕ) := ∀ x : Bits r,
  same (p.form (unpack r x) (unpack r x)) (unpack 2 ((t >>> (2*x.val)) % 4))

def Real (P : First (r+n)) (x y : Bits r) :=
  ∃ v, front r n v = unpack r x ∧ front r n (P v) = unpack r y

theorem Real.add_pair {P : First (r+n)} {x y u v : Bits r}
    (hx : Real P x y) (hu : Real P u v) : Real P (add x u) (add y v) := by
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hu
  exact ⟨a+b,by rw [map_add,ha,hb,add,unpack_xor],
    by rw [map_add,map_add,ha',hb',add,unpack_xor]⟩

theorem read (P : First (r+n)) (x : Bits r) : ∃ y, Real P x y := by
  obtain ⟨v,hv⟩ := (Three.coords r n).surjective (unpack r x,0)
  obtain ⟨y,hy⟩ := (unpack_bijective r).surjective (front r n (P v))
  exact ⟨y,v,congrArg Prod.fst hv,hy.symm⟩

variable {s : Family (r+n) 2} {p : Factors r} {a : I → First r} {as : I → List ℕ}
  {t : ℕ} {b c d e : Bits r}

theorem recognize (h : Represents s (front r n) p) (ht : Table p t)
    (ha : ∀ i, Encodes (a i) (as i))
    (hs : ∀ k, Samples t as (Three.qcols k) b c d e)
    (P : First (r+n)) (hp : P ∈ parent s) : ∃ i, ∀ x, front r n (P x) = a i (front r n x) := by
  obtain ⟨Q,hq⟩ := (middle_match_iff s s P).mp hp
  obtain ⟨k,rfl⟩ := Three.surjQ Q
  have hm {x y : Bits r} (hx : Real P x y) : rel t (Three.qcols k) x y := by
    obtain ⟨v,hv,hw⟩ := hx
    have hh := hq v
    rw [quad,quad,h,h,hv,hw,funext (ht x),funext (ht y),← (Three.encQ k).apply] at hh
    exact unpack_inj (applyBits_lt (Three.encQ k).2.1 _) (Nat.mod_lt _ (by decide)) hh
  obtain ⟨B,hB⟩ := read P b
  obtain ⟨C,hC⟩ := read P c
  obtain ⟨D,hD⟩ := read P d
  obtain ⟨E,hE⟩ := read P e
  obtain ⟨i,hi⟩ := hs k B (hm hB) C (hm hC) (hm (hB.add_pair hC)) D (hm hD)
    (hm (hB.add_pair hD)) (hm (hC.add_pair hD)) E (hm hE)
    (hm (hB.add_pair hE)) (hm (hC.add_pair hE)) (hm (hD.add_pair hE))
  refine ⟨i,fun v => ?_⟩
  obtain ⟨x,hx⟩ := (unpack_bijective r).surjective (front r n v)
  obtain ⟨y,hy⟩ := (unpack_bijective r).surjective (front r n (P v))
  have hr : Real P x y := ⟨v,hx.symm,hy.symm⟩
  have eq := hi x y (hm hr) (hm (hr.add_pair hB)) (hm (hr.add_pair hC))
    (hm (hr.add_pair hD)) (hm (hr.add_pair hE))
  change unpack r x.val = _ at hx
  rw [← hx,← (ha i).apply,eq]
  exact hy.symm

#print axioms recognize

end Gruppen2048.Binary.Third.Wide.Diagonal
