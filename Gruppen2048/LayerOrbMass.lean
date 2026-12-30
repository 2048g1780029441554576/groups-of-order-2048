module

public import Gruppen2048.LayerOrbCover

/-! Massenargument für U- und V-Bahnen. Wir benötigen keine effektive
Gruppenwirkung auf den abstrakten Unterräumen. Bei Kollision zweier
Bilder zählt der Quotient der Transporte zum Stabilisator. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide

variable {I J X G H S : Type}

theorem saturate [Finite X] [Finite J] (f : J → X) (hi : Function.Injective f)
    (hc : Nat.card X ≤ Nat.card J) : Function.Surjective f :=
  ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,le_antisymm (Nat.card_le_card_of_injective f hi) hc⟩).2

theorem orbit_bound [Group H] [Finite G] [Finite X] [Finite S] [Nonempty G]
    (f : G → X) (g : G → H) (hg : Function.Injective g) (s : S → H)
    (hf : ∀ a b, f a = f b → ∃ t, s t = g a * (g b)⁻¹)
    (c : ℕ) (hc : c * Nat.card S ≤ Nat.card G) : c ≤ Nat.card (Set.range f) := by
  choose r hr using fun x : Set.range f => x.property
  let y (a : G) : Set.range f := ⟨f a,a,rfl⟩
  choose t ht using fun a => hf a (r (y a)) (hr (y a)).symm
  have hi : Function.Injective (fun a => (y a,t a)) := by
    intro a b he
    obtain ⟨hy,ht'⟩ := Prod.mk.inj he
    have hh := ht a
    rw [ht',ht,hy] at hh
    exact hg (mul_right_cancel hh.symm)
  have he := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod] at he
  have hn : Nonempty S := Nonempty.map t inferInstance
  exact Nat.le_of_mul_le_mul_right (hc.trans he) Nat.card_pos

theorem orbit_cover [Fintype I] [Finite X] (f : I → G → X) (c : I → ℕ)
    (hs : ∀ i j g h, f i g = f j h → i = j)
    (hb : ∀ i, c i ≤ Nat.card (Set.range (f i))) (hm : Nat.card X ≤ ∑ i, c i) :
    ∀ x, ∃ i g, f i g = x := by
  let Y := Σ i : I, Set.range (f i)
  let m (y : Y) := y.2.val
  have hi : Function.Injective m := by
    rintro ⟨i,⟨_,g,rfl⟩⟩ ⟨j,⟨_,h,rfl⟩⟩ he
    have hij := hs i j g h he
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have hc : Nat.card X ≤ Nat.card Y := by
    rw [show Nat.card Y = ∑ i, Nat.card (Set.range (f i)) from Nat.card_sigma]
    exact hm.trans (Finset.sum_le_sum (fun i _ => hb i))
  intro x
  obtain ⟨⟨i,⟨_,g,rfl⟩⟩,he⟩ := saturate m hi hc x
  exact ⟨i,g,he⟩

variable {d e h k n : ℕ} {a : I → Frame d e h k} {s : Family d e}

def grass (n k : ℕ) : ℕ := frames n k / frames k k

theorem grass_mono {m n : ℕ} (hm : m ≤ n) (k : ℕ) : grass m k ≤ grass n k := by
  apply Nat.div_le_div_right
  unfold frames
  exact Finset.prod_le_prod (fun i _ =>
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (Nat.succ_pos 1) hm) _)

/-- Vollständigkeit mit expliziten Unterräumen, etwa kleinen Bahnen. -/
theorem Over.enumerate [Finite J] (p : J → SolvePairs s h)
    (hd : Module.finrank F (solveSpace s) ≤ n)
    (hm : grass n h ≤ Nat.card J)
    (hs : ∀ i j, SolveRelated (p i) (p j) → i = j)
    (hw : ∀ i, Above a (ofPair (p i))) : Over a s := by
  intro U
  let f (i : J) : Planes s h := ⟨solveRange (p i),solveRange_finrank _⟩
  have hi : Function.Injective f := fun i j he =>
    hs i j ((solveRange_eq_iff _ _).mp (congrArg Subtype.val he))
  have hc : Nat.card (Planes s h) ≤ Nat.card J := by
    rw [planes_card s h (datum U).solve_bound]
    exact (grass_mono hd h).trans hm
  obtain ⟨i,he⟩ := saturate f hi hc U
  exact Above.replace (p i) (congrArg Subtype.val he) (hw i)

/-- Eine Zeile pro U-Bahn, einschließlich aller nicht fortsetzbaren U.
Die Stabilisatorordnung darf durch eine obere Schranke ersetzt werden. -/
theorem Over.mass [Fintype J] (p : J → SolvePairs s h) (c : J → ℕ)
    (hd : Module.finrank F (solveSpace s) ≤ n) (hm : grass n h ≤ ∑ i, c i)
    (hs : ∀ i j g, (ofPair (p i)).Admits (ofPair (p j)) g → i = j)
    (hb : ∀ i, c i * Nat.card (ofPair (p i)).stabilizer ≤ Nat.card (parent s))
    (hw : ∀ i, Above a (ofPair (p i))) : Over a s := by
  have aux (i : J) (g : parent s) : ∃ U : Planes s h, ∃ Q Z,
      (datum U).Admits (ofPair (p i)) (g.val,Q,Z) := by
    obtain ⟨Q,hQ⟩ := (middle_match_iff s s g.val).mp g.property
    obtain ⟨U,Z,hZ⟩ := lift_parent s (ofPair (p i)) g.val Q hQ
    exact ⟨U,Q,Z,hZ⟩
  choose f Q Z hf using aux
  have sep (i j : J) (g t : parent s) (he : f i g = f j t) : i = j := by
    have hh := hf i g
    rw [he] at hh
    exact hs i j _ (hh.symm.trans (hf j t))
  have bound (i : J) : c i ≤ Nat.card (Set.range (f i)) := by
    apply orbit_bound (f i) Subtype.val Subtype.val_injective
      (fun z : (ofPair (p i)).stabilizer => z.val.1) _ _ (hb i)
    intro g t he
    have hh := hf i g
    rw [he] at hh
    exact ⟨⟨_,(hf i t).symm.trans hh⟩,rfl⟩
  intro U
  have hc : Nat.card (Planes s h) ≤ ∑ i, c i := by
    rw [planes_card s h (datum U).solve_bound]
    exact (grass_mono hd h).trans hm
  obtain ⟨i,g,rfl⟩ := orbit_cover f c sep bound hc U
  exact (hw i).transport (hf i g)

#print axioms Over.enumerate
#print axioms Over.mass

end Gruppen2048.Binary.Fourth.Layer.Orb
