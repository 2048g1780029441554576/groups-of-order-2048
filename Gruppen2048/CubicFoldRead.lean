module

public import Gruppen2048.CubicFoldTarget

/-! Eine einzige Liste adressiert alle Gleichungen des Tensorgesetzes.
(i,i,j) steht für das geordnete Paar i,j. Für eine Tripelgleichung
sind die drei Positionen streng aufsteigend. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

abbrev Test := ℕ × ℕ × ℕ
abbrev Laws (d : ℕ) := (Fin d × Fin d → F) × (Triples d → F)
abbrev Covers (d : ℕ) (ts : List Test) :=
  (∀ i j : Fin d, (i.val,i.val,j.val) ∈ ts) ∧
  ∀ i j k : Fin d, i < j → j < k → (i.val,j.val,k.val) ∈ ts

variable {d : ℕ} {ts : List Test}

def lawRow (d : ℕ) (t : Test) : Laws d →ₗ[F] F :=
  if h : t.1 = t.2.1 ∧ t.1 < d ∧ t.2.2 < d then
    (LinearMap.proj (⟨t.1,h.2.1⟩,⟨t.2.2,h.2.2⟩)).comp (LinearMap.fst _ _ _)
  else if g : t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.2 < d then
    let i : Fin d := ⟨t.1,lt_trans g.1 (lt_trans g.2.1 g.2.2)⟩
    let j : Fin d := ⟨t.2.1,lt_trans g.2.1 g.2.2⟩
    let k : Fin d := ⟨t.2.2,g.2.2⟩
    (LinearMap.proj (⟨(i,j,k),g.1,g.2.1⟩ : Triples d)).comp (LinearMap.snd _ _ _)
  else 0

def readLaw (d : ℕ) (ts : List Test) : Laws d →ₗ[F] Vec ts.length :=
  LinearMap.pi fun p => lawRow d ts[p.val]!

theorem lawRow_pair (u : Laws d) (i j : Fin d) :
    lawRow d (i.val,i.val,j.val) u = u.1 (i,j) := by
  rw [lawRow,dite_eq_left (show i.val = i.val ∧ i.val < d ∧ j.val < d from
    ⟨rfl,i.isLt,j.isLt⟩)]
  rfl

theorem lawRow_triple (u : Laws d) (i j k : Fin d) (h : i < j) (g : j < k) :
    lawRow d (i.val,j.val,k.val) u = u.2 ⟨(i,j,k),h,g⟩ := by
  rw [lawRow,dite_eq_right (by exact fun a => (ne_of_lt (show i.val < j.val from h)) a.1),
    dite_eq_left (show i.val < j.val ∧ j.val < k.val ∧ k.val < d from ⟨h,g,k.isLt⟩)]
  rfl

theorem readLaw_injective (ht : Covers d ts) : Function.Injective (readLaw d ts) := by
  intro u v he
  have eq (t : Test) (hm : t ∈ ts) : lawRow d t u = lawRow d t v := by
    obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp hm
    have hu := congrFun he ⟨p,hp⟩
    change lawRow d ts[p]! u = lawRow d ts[p]! v at hu
    rwa [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hp,Option.getD_some] at hu
  refine Prod.ext (funext fun ⟨i,j⟩ => ?_) (funext fun ⟨⟨i,j,k⟩,h,g⟩ => ?_)
  · simpa only [lawRow_pair] using eq _ (ht.1 i j)
  · simpa only [lawRow_triple _ i j k h g] using eq _ (ht.2 i j k h g)

end Gruppen2048.Binary.Third.Pairing.Fold
