module

public import Gruppen2048.CubicFoldFixed
public import Gruppen2048.CubicFoldMiddle
public import Gruppen2048.CubicFoldWordRank
public import Gruppen2048.CubicFoldSample
public import Gruppen2048.CubicEvalTotal

/-! Die Spalten zu den freien Parametern sind durch die Nummer eines
Basisvektors im Träger und die Nummer eines Monoms bestimmt. -/

@[expose] public section

namespace Gruppen2048.Binary.Third.Pairing.Fold

variable {i m d n : ℕ} {ps : Places} {ts : List Test} {P : First d}
    {gs fs us : List ℕ} {L : Submodule F (Target d)}

def grid (i m : ℕ) (f : ℕ → ℕ → ℕ) :=
  (List.range i).flatMap fun j => (List.range m).map (f j)

theorem grid_mem (i m : ℕ) (f : ℕ → ℕ → ℕ) (x : ℕ) :
    x ∈ grid i m f ↔ ∃ (j : Fin i) (p : Fin m), f j.val p.val = x := by
  simp only [grid,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨j,hj,p,hp,h⟩
    exact ⟨⟨j,hj⟩,⟨p,hp⟩,h⟩
  · rintro ⟨j,p,h⟩
    exact ⟨j.val,j.isLt,p.val,p.isLt,h⟩

theorem grid_values {W : Type} [AddCommGroup W] [Module F W]
    (hp : GoodPlaces d m ps) (e : W →ₗ[F] Vec n) (M : Params d i →ₗ[F] W)
    (f : ℕ → ℕ → ℕ) (hf : ∀ (j : Fin i) (p : Fin m),
      unpack n (f j.val p.val) = e (M (paramCol hp j p))) :
    values n (grid i m f) = e '' {w : W | ∃ (j : Fin i) (p : Fin m),
      M (paramCol hp j p) = w} := by
  ext w
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,p,rfl⟩ := (grid_mem _ _ _ _).mp hx
    exact ⟨_,⟨j,p,rfl⟩,(hf j p).symm⟩
  · rintro ⟨w,⟨j,p,rfl⟩,rfl⟩
    exact ⟨_,(grid_mem _ _ _ _).mpr ⟨j,p,rfl⟩,hf j p⟩

def BasisWords (B : Vec i ≃ₗ[F] L) (us : List ℕ) : Prop :=
  ∀ j : Fin i, unpack (d+1) us[j.val]! = targetMap d (B (unit j)).val

def checkAt (d m : ℕ) (ps : Places) (ts : List Test) (gs fs us : List ℕ)
    (j p : ℕ) : ℕ :=
  checkCol d m ps ts fs p us[j]! (actTarget d gs us[j]!)

def evalDim (d m i : ℕ) (ps : Places) (ts : List Test) (gs fs us : List ℕ) : ℕ :=
  i*m - boundedRank (ts.length + m*(d+1)) (grid i m (checkAt d m ps ts gs fs us))

theorem evalDim_eq (hp : GoodPlaces d m ps) (ht : Covers d ts) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (B : Vec i ≃ₗ[F] L) (hb : BasisWords B us) :
    evalDim d m i ps ts gs fs us = Module.finrank F (family P L) := by
  rw [family_rank P B,paramCol_dim hp,evalDim]
  congr 1
  apply boundedRank_of_span _ (checkPack_injective hp ht)
  rw [paramCol_range hp,Submodule.map_span,
    grid_values hp (checkPack hp ts) (constraints P B) _ (fun j p =>
      checkCol_ok hp ts hg hf B j p (hb j))]

def midAt (m k r : ℕ) (f : ℕ → ℕ → ℕ) (j p : ℕ) :=
  catBits ((k+1)*m) (spread m (k+1) (sampleRow k r j <<< 1) <<< p) (f j p)

noncomputable def sampleAt (B : Vec i ≃ₗ[F] L) (k r : ℕ) :=
  (sampleEquiv (sample B) k).symm (unpack (i*k) r)

theorem mid_values (hp : GoodPlaces d m ps) (ts : List Test) (hg : DualColumns P gs)
    (hf : Represents (coeffCodec hp) (changeCoeffs P 1) fs)
    (B : Vec i ≃ₗ[F] L) (hb : BasisWords B us) (k r : ℕ) :
    values ((k+1)*m+(ts.length+m*(d+1)))
      (grid i m (midAt m k r (checkAt d m ps ts gs fs us))) =
    catMap (flatten (coeffCodec hp) k) (checkPack hp ts) ''
      {w | ∃ (j : Fin i) (p : Fin m),
        middleMap (rowAction B) (sampleAt B k r) (constraints P B) (paramCol hp j p) = w} := by
  apply grid_values hp
  exact fun j p => middle_word hp B _ _ _ j p (sampleRow_ok (sample B) k r j)
    (checkCol_ok hp ts hg hf B j p (hb j))

end Gruppen2048.Binary.Third.Pairing.Fold
