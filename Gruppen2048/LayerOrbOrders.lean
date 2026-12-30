module

public import Gruppen2048.LayerOrbActive

/-! Die Stabilisatoren auf allen drei Stufen haben denselben Faktor
für die unbenutzten Argumente. Bei den Massen darf er entfallen. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide
variable {d e h k r n : ℕ} {I : Type} {E : Split d r n}
  {A B : Datum d e h} {s : Family d e} {u : I → First r}

def LowerLink (A B : Datum d e h) (P : First d) :=
  ∃ (Q : First e) (Z : First h), A.Admits B (P,Q,Z)

theorem lower_order (A : Datum d e h) :
    Nat.card A.stabilizer = Nat.card {P // LowerLink A A P} := by
  let f (g : A.stabilizer) : {P // LowerLink A A P} :=
    ⟨g.val.1,g.val.2.1,g.val.2.2,g.property⟩
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨fun _ _ he =>
    first_inj A (Subtype.ext (congrArg (fun x : {P // LowerLink A A P} => x.val) he)),?_⟩
  rintro ⟨P,Q,Z,hp⟩
  exact ⟨⟨(P,Q,Z),hp⟩,rfl⟩

def rep (E : Split d r n) (u : I → First r) (i : I) := block E (u i) 1 0

def factor (r n : ℕ) := frames n n * 2^(r*n)

theorem block_equiv (D : BlockData s E u) (f : First d → Prop)
    (hp : ∀ P, f P → P ∈ parent s)
    (ht : ∀ P R, (∀ x, (E (P x)).1 = (E (R x)).1) → f P → f R) :
    Function.Bijective (fun z : {i // f (rep E u i)} × First n × Wide.Lower r n =>
      (⟨block E (u z.1.val) z.2.1 z.2.2,ht _ _ (fun x => by
        rw [rep,block_apply,block_apply]) z.1.property⟩ : {P // f P})) := by
  constructor
  · rintro ⟨⟨i,hi⟩,a,b⟩ ⟨⟨j,hj⟩,c,t⟩ he
    have h : block E (u i) a b = block E (u j) c t := congrArg Subtype.val he
    obtain ⟨hij,rfl,rfl⟩ := block_eq E h
    obtain rfl := D.inj hij
    rfl
  · rintro ⟨P,hP⟩
    obtain ⟨i,hi⟩ := (D.iff P).mp (hp P hP)
    obtain ⟨c,b,hb⟩ := exists_block E P (u i) hi
    have hm : f (rep E u i) := ht P _ (fun x => by rw [hi,rep,block_apply]) hP
    exact ⟨(⟨i,hm⟩,c,b),Subtype.ext hb.symm⟩

theorem block_order [Finite I] (D : BlockData s E u) (f : First d → Prop)
    (hp : ∀ P, f P → P ∈ parent s)
    (ht : ∀ P R, (∀ x, (E (P x)).1 = (E (R x)).1) → f P → f R) :
    Nat.card {P // f P} = Nat.card {i // f (rep E u i)} * factor r n := by
  let := finite_basis n
  rw [← Nat.card_congr (Equiv.ofBijective _ (block_equiv D f hp ht)),
    Nat.card_prod,Third.Support.lower_card]
  rfl

theorem parent_order [Finite I] (D : BlockData s E u) :
    Nat.card (parent s) = Nat.card I * factor r n := by
  let := finite_basis n
  rw [← Nat.card_congr (Equiv.ofBijective _ D.bijective),Nat.card_prod,
    Third.Support.lower_card]
  rfl

theorem lower_block_order [Finite I] (D : BlockData A.s E u) (hu : Supported E A.s) :
    Nat.card A.stabilizer =
      Nat.card {i // LowerLink A A (rep E u i)} * factor r n := by
  rw [lower_order]
  apply block_order D
  · rintro P ⟨Q,Z,hp⟩
    exact (middle_match_iff _ _ _).mpr ⟨Q,hp.quad_eq⟩
  · rintro P R he ⟨Q,Z,hp⟩
    exact ⟨Q,Z,hu.admits he hp⟩

theorem upper_block_order [Finite I] {a : Frame d e h k} (D : BlockData a.1.s E u)
    (hu : Supported E a.1.s) :
    Nat.card (stab a) =
      Nat.card {i // Link a a (rep E u i)} * factor r n := by
  apply block_order D (Link a a)
  · rintro P ⟨Q,Z,U,hp,_,_⟩
    exact (middle_match_iff _ _ _).mpr ⟨Q,hp.quad_eq⟩
  · exact fun _ _ he => hu.link he

theorem lower_blocks (D : BlockData A.s E u) (heq : A.s = B.s)
    (hu : Supported E B.s) {g : Changes3 d e h} (hg : A.Admits B g) :
    ∃ i, LowerLink A B (rep E u i) := by
  rcases g with ⟨P,Q,Z⟩
  have hp : P ∈ parent A.s := by
    have he := (middle_match_iff A.s B.s P).mpr ⟨Q,hg.quad_eq⟩
    rw [← heq] at he
    exact he
  obtain ⟨i,hi⟩ := (D.iff P).mp hp
  exact ⟨i,Q,Z,hu.admits (fun x => by rw [hi,rep,block_apply]) hg⟩

theorem upper_blocks {a b : Frame d e h k} (D : BlockData a.1.s E u)
    (h : a.1.s = b.1.s) (hu : Supported E b.1.s) {P : First d} (hp : Link a b P) :
    ∃ i, Link a b (rep E u i) := by
  obtain ⟨Q,Z,U,hg,ht,hc⟩ := hp
  have he := (middle_match_iff a.1.s b.1.s P).mpr ⟨Q,hg.quad_eq⟩
  rw [← h] at he
  obtain ⟨i,hi⟩ := (D.iff P).mp he
  exact ⟨i,hu.link (P := P) (fun x => by rw [hi,rep,block_apply]) ⟨Q,Z,U,hg,ht,hc⟩⟩

theorem lower_ratio [Finite I] (D : BlockData A.s E u) (hu : Supported E A.s) (c : ℕ)
    (hc : c * Nat.card {i // LowerLink A A (rep E u i)} ≤ Nat.card I) :
    c * Nat.card A.stabilizer ≤ Nat.card (parent A.s) := by
  rw [parent_order D,lower_block_order D hu,← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

theorem upper_ratio [Finite I] {a : Frame d e h k} (D : BlockData a.1.s E u)
    (hu : Supported E a.1.s) (c : ℕ)
    (hc : c * Nat.card {i // Link a a (rep E u i)} ≤ Nat.card {i // LowerLink a.1 a.1 (rep E u i)}) :
    c * Nat.card (stab a) ≤ Nat.card a.1.stabilizer := by
  rw [upper_block_order D hu,lower_block_order D hu,← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

#print axioms upper_ratio
#print axioms lower_ratio
#print axioms upper_blocks
#print axioms lower_blocks

end Gruppen2048.Binary.Fourth.Layer.Orb
