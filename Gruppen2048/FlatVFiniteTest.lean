module
public import Gruppen2048.FlatVEdge

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

abbrev Sextet := Fin 6 → Fin 2048

def witnessOf (f : Sextet) : ProofRow := ⟨f 0,f 1,f 2,f 3,f 4,f 5⟩

theorem finite_test (u v : Param) :
    label u = label v ↔ ∃ f : Sextet, (witnessOf f).check u v := by
  constructor
  · intro h
    obtain ⟨g,x,y,z,hl⟩ := (link_iff u v).mp h
    have hh : Arrow (raw u) (raw v) (columnsOf (triple v) g x y z) := by
      rw [raw_eq,raw_eq]
      exact ⟨g,x,y,z,hl,rfl⟩
    obtain ⟨⟨B,Z,H⟩,x,y,z,he,_⟩ := hh
    obtain ⟨b,hb⟩ := decode_all B
    obtain ⟨a,ha⟩ := decode_all Z
    obtain ⟨c,hc⟩ := decode_all H
    obtain ⟨d,hd⟩ := decode_all x
    obtain ⟨f,hf⟩ := decode_all y
    obtain ⟨k,hk⟩ := decode_all z
    refine ⟨![b,a,c,d,f,k],?_⟩
    change (ProofRow.mk b a c d f k).check u v
    simp only [ProofRow.check,ProofRow.images,hb,ha,hc,hd,hf,hk]
    exact (inspect_iff (raw_good v) _ _ _ _).mpr he
  rintro ⟨f,h⟩
  exact (certified _ _).mpr ⟨_,h⟩

def Apart (r : Fin 36047 → Param) :=
  ∀ a b, a.val < b.val → ∀ f : Sextet, ¬ (witnessOf f).check (r a) (r b)

theorem apart_iff (r : Fin 36047 → Param) : Apart r ↔ Function.Injective (label ∘ r) := by
  constructor
  · intro h a b he
    rcases lt_trichotomy a b with hl|hl|hl
    · obtain ⟨f,hf⟩ := (finite_test (r a) (r b)).mp he
      exact (h a b hl f hf).elim
    · exact hl
    obtain ⟨f,hf⟩ := (finite_test (r b) (r a)).mp he.symm
    exact (h b a hl f hf).elim
  intro hi a b hl f hf
  have he : a = b := hi ((finite_test (r a) (r b)).mpr ⟨f,hf⟩)
  exact (ne_of_lt hl) (congrArg Fin.val he)

#print axioms finite_test
#print axioms apart_iff
end Gruppen2048.Flat.V
