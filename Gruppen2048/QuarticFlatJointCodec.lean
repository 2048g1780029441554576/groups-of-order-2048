module

public import Gruppen2048.QuarticFlatJointGenerate
public import Gruppen2048.CubicFoldKron

/-! Concatenating the output blocks of the simultaneous matrix using the existing bit codecs. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing.Fold Base.Many

open Third.Pairing Incidence

variable {d m k b r : ℕ} {ps : Places} {ts : List Test}
    {g : BasisChange d} {C : Covec d} {X : Floor d r} {K : BasisChange k} {M : Marks d k}
    {t : Term k}

noncomputable def pile (hp : GoodPlaces d m ps) (k : ℕ) :
    (Fin k → Coeffs d) →ₗ[F] Vec (k*m) where
  toFun a z := coeffCodec hp (a (finProdFinEquiv.symm z).1) (finProdFinEquiv.symm z).2
  map_add' a b := by funext z; simp
  map_smul' c a := by funext z; simp

theorem pile_apply (hp : GoodPlaces d m ps) (a : Fin k → Coeffs d) (i : Fin k) (p : Fin m) :
    pile hp k a (finProdFinEquiv (i,p)) = coeffCodec hp (a i) p := by
  simp only [pile,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]

theorem pile_inj (hp : GoodPlaces d m ps) (k : ℕ) : Function.Injective (pile hp k) := by
  intro u v h
  funext i
  apply (coeffCodec hp).injective
  funext p
  rw [← pile_apply,← pile_apply,h]

def width (m b k l : ℕ) := m + (b*m + (k*m + (m+l)))

noncomputable def encodeOut (hp : GoodPlaces d m ps) (ts : List Test) (k b : ℕ) :
    Output d k b →ₗ[F] Vec (width m b k ts.length) :=
  catMap (coeffCodec hp).toLinearMap (catMap (pile hp b) (catMap (pile hp k)
    (catMap (coeffCodec hp).toLinearMap (readLaw d ts))))

theorem encode_inj (hp : GoodPlaces d m ps) (ht : Covers d ts) (k b : ℕ) :
    Function.Injective (encodeOut hp ts k b) :=
  catMap_injective _ _ (coeffCodec hp).injective (catMap_injective _ _ (pile_inj hp b)
    (catMap_injective _ _ (pile_inj hp k) (catMap_injective _ _ (coeffCodec hp).injective
      (readLaw_injective ht))))

def combine (m b k x y z u v : ℕ) :=
  catBits m x (catBits (b*m) y (catBits (k*m) z (catBits m u v)))

theorem combine_eq (hp : GoodPlaces d m ps) (ts : List Test)
    {x y z u v : ℕ} {a : Output d k b}
    (hx : unpack m x = coeffCodec hp a.1)
    (hy : unpack (b*m) y = pile hp b a.2.1)
    (hz : unpack (k*m) z = pile hp k a.2.2.1)
    (hu : unpack m u = coeffCodec hp a.2.2.2.1)
    (hv : unpack ts.length v = readLaw d ts a.2.2.2.2) :
    unpack (width m b k ts.length) (combine m b k x y z u v) = encodeOut hp ts k b a :=
  unpack_cat (coeffCodec hp).toLinearMap _ hx (unpack_cat _ _ hy
    (unpack_cat _ _ hz (unpack_cat (coeffCodec hp).toLinearMap _ hu hv)))

theorem pile_one (hp : GoodPlaces d m ps) (i : Fin k) {w : ℕ} {a : Coeffs d}
    (hw : coeffCodec hp a = unpack m w) (hb : w < 2 ^ m) :
    unpack (k*m) (w <<< (i.val*m)) = pile hp k (fun j => if i = j then a else 0) := by
  funext p
  obtain ⟨⟨j,z⟩,rfl⟩ := finProdFinEquiv.surjective p
  rw [shift_block hb,pile_apply]
  split <;> simp [hw]

end Gruppen2048.Binary.Fourth.Flat.Joint
