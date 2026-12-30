module
public import Gruppen2048.FlatSOrbit

/-! Die Bahnen der Bitfelder bilden einen vollständigen und getrennten
Katalog für [6,2,1,1,1] im zweiten Fall. -/
@[expose] public section
namespace Gruppen2048.Flat.S.Row

open Binary Mask
variable (c : Row)

theorem flip_iso (a b : Bits) (x y : Bool) (hx : x = true → lin c = true)
    (hy : y = true → mix c = true) (hxy : ¬(x = true ∧ y = true))
    (h : ∀ z, valQ (form b) z = (valQ (form a) z ^^ delta c x y (std c z))) :
    Nonempty ((data c (form b)).M ≃* (data c (form a)).M) := by
  obtain ⟨m,hm,hd,hs⟩ := toggle c _ _ hx hy hxy
  apply Data.move_iso m
  refine ⟨hd.symm,rfl,(std_full c _).mpr hm,fun z => ?_⟩
  change valQ (form b) z = (valQ (form a) z ^^ sh (atI c) m (std c z))
  rw [h,hs _ ((std_full _ _).mp ⟨z,rfl⟩)]

theorem edge_iso {a b : Bits} (h : edge 15 (genes c) a b) :
    Nonempty ((data c (form b)).M ≃* (data c (form a)).M) := by
  obtain ⟨g,hg,rfl⟩ := h
  rcases (gene c).mp hg with ⟨i,j,hi,hij,rfl⟩|⟨hm,rfl⟩|⟨hl,rfl⟩
  · exact Data.linear_iso ⟨rfl,transv i j hij,(keep c _).mpr (transv_fix hij hi),act_shear a hij⟩
  · apply flip_iso c a _ false true (by simp) (fun _ => hm) (by simp)
    intro z
    rw [delta_std _ _ _ _ (fun _ => hm)]
    simpa using act_toggle a 1 z
  · apply flip_iso c a _ true false (fun _ => hl) (by simp) (by simp)
    intro z
    rw [delta_std _ _ _ _ (by simp)]
    simpa using act_toggle a 0 z

abbrev Target := Labels 6 2 1
abbrev Entry (l : Target) := ((catalog 6 2 1).entry l).H

noncomputable def label (a : Bits) : Target :=
  ((model_iff).mp (data c (form a)).shape).choose

theorem realizes (a : Bits) : Nonempty (Entry (label c a) ≃* (data c (form a)).M) :=
  ((model_iff).mp (data c (form a)).shape).choose_spec

theorem label_iff {c k : Row} {a b : Bits} :
    label c a = label k b ↔ Nonempty ((data k (form b)).M ≃* (data c (form a)).M) := by
  obtain ⟨f⟩ := realizes c a
  obtain ⟨g⟩ := realizes k b
  rw [← iso_iff]
  constructor
  · rintro ⟨l⟩
    exact ⟨(g.symm.trans l.symm).trans f⟩
  rintro ⟨l⟩
  exact ⟨(f.trans l.symm).trans g.symm⟩

noncomputable def entry : Cell c → Target :=
  Quot.lift (label c) (fun _ _ h => label_iff.mpr (edge_iso c h))

abbrev All := Σ c : Row, Cell c

noncomputable def lookup (x : All) := entry x.1 x.2

theorem injective : Function.Injective lookup := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  induction a using Quot.inductionOn with
  | h a =>
    induction b using Quot.inductionOn with
    | h b =>
      intro h
      obtain ⟨f⟩ := label_iff.mp (show label i a = label j b from h)
      have hi := (standard_necessary f).1
      subst j
      exact congrArg (Sigma.mk i) (orbit_of_iso i a b f)

theorem surjective : Function.Surjective lookup := by
  intro l
  let e := (catalog 6 2 1).entry l
  obtain ⟨a,⟨f⟩⟩ := represent (d := 5) e.shape
  obtain ⟨c,q,⟨g⟩⟩ := standard a
  obtain ⟨b,rfl⟩ := form_surj q
  obtain ⟨h⟩ := realizes c b
  refine ⟨⟨c,orbit c b⟩,?_⟩
  change label c b = l
  exact (iso_iff _ _).mp ⟨(h.trans g).trans f⟩

theorem card : Nat.card Target = Nat.card All :=
  (Nat.card_congr (Equiv.ofBijective lookup ⟨injective,surjective⟩)).symm

end Gruppen2048.Flat.S.Row
