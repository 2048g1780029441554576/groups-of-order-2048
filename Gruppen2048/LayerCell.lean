module

public import Gruppen2048.LayerTranslate
public import Gruppen2048.QuarticAffine

/-! Die Translationen der obersten Schicht zerlegen die markierte Faser
in disjunkte Teilmengen. Über einer festen unteren Klasse gilt eine
affine Gleichung im Quotienten nach genau ihrem Translationsstabilisator. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Start

open Third

variable {d e h k : ℕ} {A : Datum d e h} {r : Next A k} (o : Start r)

abbrev Points (r : Next A k) := Fibre (⟨A,r⟩ : Frame d e h k)
abbrev Sym (r : Next A k) := stab (⟨A,r⟩ : Frame d e h k)

variable {x y : Lower r} {p q : Pair d → Vec k}

theorem translate (he : o.classOf (x,p) = o.classOf (y,q)) (l : Pair d → Vec k) :
    o.classOf (x,p+l) = o.classOf (y,q+l) := by
  have hs := o.step_add (OnTop.one _) ((point_eq _ _).mp he) l
  rw [top_one] at hs
  exact (point_eq _ _).mpr hs

theorem affine (P : Sym r) {U : V k ≃* V k} (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U)
    (he : P • o.classOf (x,p) = o.classOf (y,q)) (l : Pair d → Vec k) :
    P • o.classOf (x,p+l) = o.classOf (y,q+topLinear P.val U l) :=
  (smul_iff P _ _).mpr (o.step_add ht ((smul_iff P _ _).mp he) l)

def periods (x : Lower r) : Submodule F (Pair d → Vec k) where
  carrier := {p | o.classOf (x,p) = o.classOf (x,0)}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    change o.classOf (x,p+q) = _
    exact (o.translate (p := p) (q := 0) hp q).trans (by rw [zero_add]; exact hq)
  smul_mem' c p hp := by
    rcases scalar_cases c with rfl | rfl
    · rw [zero_smul]; rfl
    · rw [one_smul]; exact hp

theorem mem_periods (x : Lower r) (p : Pair d → Vec k) :
    p ∈ o.periods x ↔ o.classOf (x,p) = o.classOf (x,0) := Iff.rfl

theorem class_eq (x : Lower r) (p q : Pair d → Vec k) :
    o.classOf (x,p) = o.classOf (x,q) ↔ p-q ∈ o.periods x := by
  rw [o.mem_periods]
  constructor
  · intro he
    have hh := o.translate he (-q)
    rw [add_neg_cancel,← sub_eq_add_neg] at hh
    exact hh
  · intro he
    have hh := o.translate (x := x) (y := x) (p := p-q) (q := 0) he q
    rwa [sub_add_cancel,zero_add] at hh

noncomputable def cell (x : Lower r) := Set.range fun p => o.classOf (x,p)

theorem cell_eq (he : o.classOf (x,p) = o.classOf (y,q)) : o.cell x = o.cell y := by
  have sub {a b : Lower r} {u v} (h : o.classOf (a,u) = o.classOf (b,v)) :
      o.cell a ⊆ o.cell b := by
    rintro _ ⟨l,rfl⟩
    exact ⟨v+(l-u),by simpa only [add_sub_cancel] using (o.translate h (l-u)).symm⟩
  exact Set.Subset.antisymm (sub he) (sub he.symm)

def deltaTop (P : First d) (U : V k ≃* V k) := topLinear P U - LinearMap.id

variable (x : Lower r) (P : Sym r) {U : V k ≃* V k}
    (ht : OnTop (⟨A,r⟩ : Frame d e h k) P.val U) (b : Pair d → Vec k)
    (hb : P • o.classOf (x,0) = o.classOf (x,b))

include ht hb in
theorem fixed_test (p : Pair d → Vec k) :
    P • o.classOf (x,p) = o.classOf (x,p) ↔ b + deltaTop P.val U p ∈ o.periods x := by
  have he := o.affine P ht hb p
  rw [zero_add] at he
  rw [he,o.class_eq,deltaTop,LinearMap.sub_apply,LinearMap.id_apply,add_sub_assoc]

include ht hb in
theorem stable : o.periods x ≤ (o.periods x).comap (deltaTop P.val U) := by
  intro p hp
  have he := o.affine P ht hb p
  rw [zero_add,(o.mem_periods x p).mp hp,hb] at he
  have hh := (o.class_eq _ _ _).mp he.symm
  rw [add_sub_cancel_left] at hh
  rw [Submodule.mem_comap,deltaTop,LinearMap.sub_apply,LinearMap.id_apply]
  exact (o.periods x).sub_mem hh hp

end Gruppen2048.Binary.Fourth.Layer.Start
