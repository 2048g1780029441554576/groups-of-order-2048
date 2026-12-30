module

public import Gruppen2048.QuarticFlatJointCodec

/-! Packing repeated coefficient blocks using the Kronecker product. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}

def repeatWord (m b : ℕ) (vs : List ℕ) (j w : ℕ) :=
  kron b m (pack (fun z => z.testBit j) vs) w

theorem repeatWord_eq (hp : GoodPlaces d m ps) (vs : List ℕ) (j : Fin k)
    {v : Fin b → Vec k} (hn : vs.length = b)
    (hv : ∀ i : Fin b, unpack k vs[i.val]! = v i)
    {q : Coeffs d} {w : ℕ} (hw : unpack m w = coeffCodec hp q) :
    unpack (b*m) (repeatWord m b vs j.val w) = pile hp b (fun i => (v i j) • q) := by
  funext z
  obtain ⟨⟨i,p⟩,rfl⟩ := finProdFinEquiv.surjective z
  rw [repeatWord,unpack_kron,pile_apply,map_smul,Pi.smul_apply,smul_eq_mul,hw]
  have hi : i.val < vs.length := hn.symm ▸ i.isLt
  have he : unpack b (pack (fun z => z.testBit j.val) vs) i = v i j := by
    rw [unpack,pack_bit _ hi]
    exact congrFun (hv i) j
  rw [he]

def freeWord (d m k b : ℕ) (ps : Places) (ts : List Test) (fs as us bs : List ℕ)
    (x j p : ℕ) :=
  let w := 2^p
  let f := fs[p]!
  let u := us[j]!
  let bv := repeatWord m b bs j w
  let av := repeatWord m k as j w ^^^ (f <<< (j*m))
  let lift := if u.testBit d then f ^^^ w else 0
  let mask := if x.testBit j then w else 0
  let law := testCol d ps ts u p
  combine m b k mask bv av lift law

def columnsFor (d m : ℕ) (ps : Places) (fs as us zs ns : List ℕ) (c : ℕ) (bs : List ℕ) (x : ℕ) :=
  let b := bs.length
  let k := as.length
  let ts := tests d
  let emit := combine m b k
  let ns' := ns.map fun u => emit u 0 0 0 0
  let xl := (List.range b).flatMap fun i => zs.map fun z => emit 0 (z <<< (i*m)) 0 0 0
  let xr := (List.range k).flatMap fun j => zs.map fun z => emit 0 0 (z <<< (j*m)) 0 0
  let lift := zs.map fun z => emit 0 0 0 (applyBits (deltaWords m fs) z) 0
  let law := (List.range m).map fun p => emit 0 0 0 0 (testCol d ps ts c p)
  let vars := (List.range k).flatMap fun j =>
    (List.range m).map fun p => freeWord d m k b ps ts fs as us bs x j p
  ns' ++ (xl ++ (xr ++ (lift ++ (law ++ vars))))

end Gruppen2048.Binary.Fourth.Flat.Joint
