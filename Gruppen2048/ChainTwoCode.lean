module

public import Gruppen2048.ChainTwoConverse
public import Gruppen2048.FlatCatalog

/-! # Fall II ab drei Einsen als Klassen skalarer Kozykel

`Code d e h`: Q mit Schichten d, e, 1^h, ein Charakter, ein skalarer Kozykel auf dessen Kern und die Bedingung `Rise`.
`bridge`: Nat.card (Flat.Labels d e h) = Nat.card (Classes d e h), für alle d, e und h ≥ 1, ohne weitere Voraussetzung. -/

@[expose] public section

namespace Gruppen2048.Chain.Two

open Gruppen2048.Binary Gruppen2048.Binary.Third Gruppen2048.Flat

open scoped commutatorElement

variable {d e h : ℕ}

/-- Es gibt g mit a(g) = 1, so dass g² und ein Element t der letzten Schicht von Q in der Erweiterung nicht vertauschen. -/
def Rise {Q : Type} [Group Q] (a : Base Q) (j : Q → Q → F) (i : ℕ) : Prop :=
  ∃ t ∈ series Q i, ∃ g, a.c g = 1 ∧ j t (g^2) + j (g^2) t = 1

structure Code (d e h : ℕ) where
  Q : Type
  [grp : Group Q]
  [fin : Finite Q]
  shape : PC.HasShape Q (d::e::List.replicate h 1)
  skip : Skip Q 2
  a : Base Q
  j : Q → Q → F
  law : a.Law j
  rise : Rise a j (h+1)

namespace Code

attribute [instance] Code.grp Code.fin

noncomputable def recipe (x : Code d e h) : Base.Recipe x.a :=
  ⟨⟨x.a.cosets.choose,x.a.cosets.choose_spec.1,x.a.cosets.choose_spec.2⟩,x.j,x.law⟩

abbrev GroupOf (x : Code d e h) := x.recipe.Model

instance (x : Code d e h) : Finite x.GroupOf := by
  let f : x.GroupOf → x.Q × (F → F) := fun y => (y.x,y.u)
  have hf : Function.Injective f := fun y z hh =>
    Base.Recipe.Model.ext (congrArg Prod.fst hh) (fun t => congrFun (congrArg Prod.snd hh) t)
  exact Finite.of_injective f hf

theorem shape_fits (hh : 1 ≤ h) (x : Code d e h) : Flat.Shape x.GroupOf d e h ∧ x.recipe.projection.Fits (h+2) := by
  obtain ⟨t,ht,g,hg,hr⟩ := x.rise
  let b := x.recipe.projection
  obtain ⟨T,rfl⟩ := b.surj t
  obtain ⟨g,rfl⟩ := b.surj g
  have r := x.recipe.reads.some
  have hgg : x.a.c (b.p (g^2)) = 0 := by rw [map_pow]; exact x.a.square _
  have hT := x.a.series_zero (by omega : 1 ≤ h+1) ht
  have qb : series x.Q (h+2) = ⊥ := x.shape.series_eq_bot (by simp)
  have hc (y : x.Q) : b.p T * y = y * b.p T := by
    have := br_mem ht y
    rw [qb,Subgroup.mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.mp this
  have hk : b.p ⁅T,g⁆ = 1 := by
    rw [map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.mpr (hc _)
  obtain ⟨u,v,hu⟩ := b.cover _ hk
  refine b.shape_of_rise x.shape hh x.skip ht hg ?_
  refine (b.pair_iff r hT hgg (hc _) ⟨u,b.lift_square hg hu⟩).mpr ?_
  rw [map_pow]; exact hr

theorem complete (hh : 1 ≤ h) {G : Type} [Group G] [Finite G] (s : Flat.Shape G d e h) :
    ∃ x : Code d e h, Nonempty (x.GroupOf ≃* G) := by
  have n := ends_of_shape s
  obtain ⟨a,b,_,hf⟩ := n.fits
  obtain ⟨j,⟨r⟩⟩ := b.read
  have hl : Line G (h+1) := layer_line s.size (by omega) (by omega)
  obtain ⟨T,hT,nT⟩ := Set.not_subset.mp hl.strict
  obtain ⟨g,hg,hn⟩ := b.rise_of_fits hf n hl hh s.skip hT nT
  have hT' : b.p T ∈ series (G ⧸ series G (h+2)) (h+1) := by
    rw [← series_map b.p b.surj]; exact Subgroup.mem_map_of_mem _ hT
  have hgg : a.c (b.p (g^2)) = 0 := by rw [map_pow]; exact a.square _
  have hk (y : G) : b.p ⁅T,y⁆ = 1 := by
    have h2 : ⁅T,y⁆ ∈ b.p.ker := by rw [hf.ker']; exact br_mem hT y
    exact h2
  obtain ⟨u,v,hu⟩ := b.cover _ (hk g)
  have hc : b.p T * b.p (g^2) = b.p (g^2) * b.p T := by
    have := hk (g^2)
    rw [map_commutatorElement] at this
    exact commutatorElement_eq_one_iff_mul_comm.mp this
  have hr := (b.pair_iff r (a.series_zero (by omega) hT') hgg hc ⟨u,b.lift_square hg hu⟩).mp hn
  have hq : PC.HasShape (G ⧸ series G (h+2)) (d::e::List.replicate h 1) := by
    intro i
    rcases Nat.lt_or_ge i (h+3) with hi | hi
    · have h5 := series_quotient_card_mul (N := series G (h+2)) (i := i) (series_antitone (by omega))
      rw [s.size i,s.size (h+2)] at h5
      have e0 : layers d e h = (d::e::List.replicate h 1) ++ [1,1] := by
        simp only [layers,List.cons_append,List.replicate_add]; rfl
      have e1 : ((layers d e h).drop i).sum = ((d::e::List.replicate h 1).drop i).sum + 2 := by
        rw [e0,List.drop_append_of_le_length (by simp; omega),List.sum_append]; rfl
      have e2 : ((layers d e h).drop (h+2)).sum = 2 := by
        rw [e0,List.drop_left' (by simp)]; rfl
      rw [e1,e2,pow_add] at h5
      exact Nat.eq_of_mul_eq_mul_right (by decide) h5
    · have h6 : series (G ⧸ series G (h+2)) (h+2) = ⊥ := by
        rw [← series_map (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _),Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
      rw [series_stays (by omega) h6,List.drop_eq_nil_of_le (by simp; omega)]; simp
  let x : Code d e h := {
    Q := G ⧸ series G (h+2), shape := hq, skip := s.skip.map _ (QuotientGroup.mk'_surjective _)
    a := a, j := j, law := r.law, rise := ⟨_,hT',_,hg,by rw [← map_pow]; exact hr⟩ }
  exact ⟨x,⟨(Base.Reads.recover x.recipe r).some.symm⟩⟩

def Same (x y : Code d e h) := Base.Related x.a y.a x.j y.j

theorem iso_iff (hh : 1 ≤ h) (x y : Code d e h) : Same x y ↔ Nonempty (x.GroupOf ≃* y.GroupOf) :=
  ⟨fun k => Base.Related.iso k x.recipe.reads.some y.recipe.reads.some,
    fun ⟨i⟩ => Base.related_of_iso x.recipe.reads.some y.recipe.reads.some (x.shape_fits hh).2 (y.shape_fits hh).2 i⟩

/-- Die Einteilung nach Gleichheit der Daten hat genau so viele Klassen wie Fall II Typen: jedes Label ist durch einen
Code vertreten, und zwei Codes gehören genau dann zum selben Label, wenn sie `Same` sind. -/
theorem bridge (hh : 1 ≤ h) : ∃ f : Code d e h → Labels d e h, Function.Surjective f ∧ ∀ x y, f x = f y ↔ Same x y := by
  choose f hf using fun x : Code d e h => model_iff.mp (x.shape_fits hh).1
  refine ⟨f,fun i => ?_,fun x y => ?_⟩
  · obtain ⟨x,⟨k⟩⟩ := complete hh ((catalog d e h).entry i).shape
    exact ⟨x,(Flat.iso_iff _ _).mp ⟨(hf x).some.trans k⟩⟩
  · rw [iso_iff hh,← Flat.iso_iff]
    exact ⟨fun ⟨k⟩ => ⟨((hf x).some.symm.trans k).trans (hf y).some⟩,
      fun ⟨k⟩ => ⟨((hf x).some.trans k).trans (hf y).some.symm⟩⟩

/-- Zählsatz: eine Liste von Codes, die jede Klasse genau einmal trifft, hat die gesuchte Länge. -/
theorem card_of_system (hh : 1 ≤ h) {I : Type} [Finite I] (x : I → Code d e h) (apart : ∀ i k, Same (x i) (x k) → i = k)
    (cover : ∀ y : Code d e h, ∃ i, Same y (x i)) : Nat.card (Labels d e h) = Nat.card I := by
  obtain ⟨f,hf,hs⟩ := bridge (d := d) (e := e) hh
  refine (Nat.card_congr (Equiv.ofBijective (fun i => f (x i)) ⟨fun i k hik => apart i k ((hs _ _).mp hik),fun l => ?_⟩)).symm
  obtain ⟨y,rfl⟩ := hf l
  obtain ⟨i,hi⟩ := cover y
  exact ⟨i,((hs _ _).mpr hi).symm⟩

end Code
end Gruppen2048.Chain.Two
