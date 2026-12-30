module

public import Gruppen2048.CubicWideSuite
public import Gruppen2048.CubicWideData623

/-! The two small stabilizers and their action on the universal product. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Wide.Three

open Pairing

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def qcols : Fin 6 → List ℕ := ![[1,2],[1,3],[2,1],[2,3],[3,1],[3,2]]
def acols : Fin 6 → List ℕ := ![as3_0,as3_1,as3_2,as3_3,as3_4,as3_5]
def zcols : Fin 6 → List ℕ := ![zs3_0,zs3_1,zs3_2,zs3_3,zs3_4,zs3_5]

noncomputable def middle (i : Fin 6) : First 2 := decode 2 (qcols i)
noncomputable def upper (i : Fin 6) : First 3 := decode 3 (acols i)
noncomputable def last (i : Fin 6) : First 3 := decode 3 (zcols i)

theorem encQ (i : Fin 6) : Encodes (middle i) (qcols i) := by
  apply decode_encodes
  fin_cases i <;> decide +kernel

theorem encA (i : Fin 6) : Encodes (upper i) (acols i) := by
  apply decode_encodes
  fin_cases i <;> decide +kernel

theorem encZ (i : Fin 6) : Encodes (last i) (zcols i) := by
  apply decode_encodes
  fin_cases i <;> decide +kernel

theorem injQ : Function.Injective middle := by
  have hc : ∀ i j : Fin 6, (∀ l k : Fin 2,
      unpack 2 (qcols i)[l.val]! k = unpack 2 (qcols j)[l.val]! k) → i = j := by
    decide +kernel
  intro i j h
  apply hc i j
  intro l k
  rw [← (encQ i).2.2,← (encQ j).2.2,h]

theorem surjQ : Function.Surjective middle := by
  let := bases 2
  suffices Function.Bijective middle from this.2
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_fin,← Nat.card_eq_fintype_card,
    show Nat.card (First 2) = frames 2 2 from basis_count 2]
  exact ⟨injQ,by decide +kernel⟩

def chop (v : Vec 3) : Vec 2 := fun j => v ⟨j.val+1,by omega⟩

theorem splitA (i : Fin 6) (v : Vec 3) :
    upper i v 0 = v 0 ∧ chop (upper i v) = middle i (chop v) := by
  have hc : ∀ (i : Fin 6) (x : Fin 8),
      unpack 3 (applyBits (acols i) x) 0 = unpack 3 x 0 ∧
      ∀ k, chop (unpack 3 (applyBits (acols i) x)) k =
        unpack 2 (applyBits (qcols i) (x.val / 2)) k := by decide +kernel
  have hd : ∀ (x : Fin 8) k, chop (unpack 3 x) k = unpack 2 (x.val / 2) k := by
    decide +kernel
  obtain ⟨x,hx⟩ := (unpack_bijective 3).surjective v
  change unpack 3 x.val = v at hx
  rw [← hx,← (encA i).apply]
  refine ⟨(hc i x).1,?_⟩
  rw [funext (hd x),← (encQ i).apply]
  exact funext (hc i x).2

theorem injA : Function.Injective upper := by
  intro i j h
  apply injQ
  apply LinearEquiv.ext
  intro v
  let u : Vec 3 := ![0,v 0,v 1]
  have hu : chop u = v := by funext k; fin_cases k <;> rfl
  rw [← hu,← (splitA i u).2,← (splitA j u).2,h]

def keep : Fin 2 → Fin 6 := ![0,5]
noncomputable def small (i : Fin 2) := middle (keep i)

theorem injSmall : Function.Injective small := by
  have hk : ∀ i j, keep i = keep j → i = j := by decide +kernel
  exact fun i j h => hk i j (injQ h)

theorem firstSmall (i : Fin 2) (v : Vec 2) : small i v 0 = v 0 := by
  have hc : ∀ (i : Fin 2) (x : Fin 4),
      unpack 2 (applyBits (qcols (keep i)) x) 0 = unpack 2 x 0 := by decide +kernel
  obtain ⟨x,hx⟩ := (unpack_bijective 2).surjective v
  change unpack 2 x.val = v at hx
  rw [← hx,small,← (encQ _).apply]
  exact hc i x

theorem surjSmall (Q : First 2) (h : ∀ v, Q v 0 = v 0) : ∃ i, Q = small i := by
  obtain ⟨i,rfl⟩ := surjQ Q
  have hc : ∀ i : Fin 6, (∀ x : Fin 4, unpack 2 (applyBits (qcols i) x) 0 =
      unpack 2 x 0) → ∃ j, i = keep j := by decide +kernel
  obtain ⟨j,rfl⟩ := hc i (fun x => by rw [(encQ _).apply,h])
  exact ⟨j,rfl⟩

def productWord (cs : List ℕ) (v w : Vec 2) : Vec 3 :=
  (v 0 * w 0) • unpack 3 cs[0]! + (v 1 * w 1) • unpack 3 cs[1]! +
    (v 0 * w 1 + v 1 * w 0) • unpack 3 cs[2]!

theorem prodZ (i : Fin 6) (v w : Vec 2) :
    last i (product (middle i v) (middle i w)) = product v w := by
  have hc : ∀ (i : Fin 6) (x y : Fin 4) (k : Fin 3),
      productWord (zcols i) (unpack 2 (applyBits (qcols i) x))
        (unpack 2 (applyBits (qcols i) y)) k = product (unpack 2 x) (unpack 2 y) k := by
    decide +kernel
  have hl (u t : Vec 2) : last i (product u t) = productWord (zcols i) u t := by
    rw [product_apply,map_add,map_add,map_smul,map_smul,map_smul,
      (encZ i).2.2,(encZ i).2.2,(encZ i).2.2]
    rfl
  obtain ⟨x,hx⟩ := (unpack_bijective 2).surjective v
  obtain ⟨y,hy⟩ := (unpack_bijective 2).surjective w
  change unpack 2 x.val = v at hx
  change unpack 2 y.val = w at hy
  rw [← hx,← hy,hl,← (encQ _).apply,← (encQ _).apply]
  exact funext (hc i x y)

#print axioms prodZ
#print axioms surjSmall

end Gruppen2048.Binary.Third.Wide.Three
