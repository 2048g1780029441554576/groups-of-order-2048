module
public import Gruppen2048.ShortNextSchreierSum

/-! Übergang von beliebigen Stabilisatoren zu einer kürzeren Erzeugerliste
auf der Faser. Es genügt, die Wirkung der Erzeuger gegenseitig darzustellen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextSchreier
open State Descent

set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Γ Δ X M : Type} [Group Γ] [Group Δ] [MulAction Γ X] [MulAction Δ M]
variable {gs : List Γ} {ds : List Δ} {q : M → X}

def Same (q : M → X) (g : Γ) (d : Δ) := ∀ m, g • q m = q (d • m)

theorem Same.mul {g h : Γ} {d e : Δ} (a : Same q g d) (b : Same q h e) :
    Same q (g*h) (d*e) := fun m => by rw [mul_smul,b m,a,mul_smul]

theorem Same.inv {g : Γ} {d : Δ} (a : Same q g d) : Same q g⁻¹ d⁻¹ := by
  intro m
  rw [inv_smul_eq_iff,a,smul_inv_smul]

theorem unit (q : M → X) : Same q (1 : Γ) (1 : Δ) := fun m => by rw [one_smul,one_smul]

structure Moves (q : M → X) (gs : List Γ) (ds : List Δ) : Prop where
  forward : ∀ g ∈ gs, ∃ d ∈ cl ds, Same q g d
  backward : ∀ d ∈ ds, ∃ g ∈ cl gs, Same q g d

theorem Moves.go (h : Moves q gs ds) {g : Γ} (hg : g ∈ cl gs) :
    ∃ d ∈ cl ds, Same q g d := by
  refine Subgroup.closure_induction (p := fun g _ => ∃ d ∈ cl ds, Same q g d)
    h.forward ⟨1,one_mem _,unit q⟩ ?_ ?_ hg
  · rintro _ _ _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a*b,mul_mem ha hb,ea.mul eb⟩
  · rintro _ _ ⟨a,ha,ea⟩
    exact ⟨a⁻¹,inv_mem ha,ea.inv⟩

theorem Moves.back (h : Moves q gs ds) {d : Δ} (hd : d ∈ cl ds) :
    ∃ g ∈ cl gs, Same q g d := by
  refine Subgroup.closure_induction (p := fun d _ => ∃ g ∈ cl gs, Same q g d)
    h.backward ⟨1,one_mem _,unit q⟩ ?_ ?_ hd
  · rintro _ _ _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨a*b,mul_mem ha hb,ea.mul eb⟩
  · rintro _ _ ⟨a,ha,ea⟩
    exact ⟨a⁻¹,inv_mem ha,ea.inv⟩

theorem Moves.transport (h : Moves q gs ds) (hq : Function.Injective q) {c : ℕ}
    (hc : Cnt (cl ds) (Set.univ : Set M) c) : Cnt (cl gs) (Set.range q) c := by
  obtain ⟨l,hl,_,hp,cover⟩ := hc
  refine ⟨l.map q,by rwa [List.length_map],?_,?_,?_⟩
  · intro x hx
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨m,rfl⟩
  · rw [List.pairwise_map]
    refine hp.imp fun {a b} hab g hg he => ?_
    obtain ⟨d,hd,e⟩ := h.go hg
    exact hab d hd (hq ((e a).symm.trans he))
  · rintro _ ⟨m,rfl⟩
    obtain ⟨a,ha,d,hd,ed⟩ := cover m (Set.mem_univ _)
    obtain ⟨g,hg,e⟩ := h.back hd
    exact ⟨q a,List.mem_map_of_mem ha,g,hg,(e a).trans (congrArg q ed)⟩

/-- Nur die Ersatzwirkung auf M benötigt Half. Für die Gruppe Γ der
ursprünglichen Erzeuger gibt es keine solche Voraussetzung. -/
theorem Moves.finish [AddCommGroup M] (h : Moves q gs ds) (hq : Function.Injective q)
    {n a c : ℕ} {f : ℕ → M} {es : List Elt} (hm : Model M n a f) (ht : St n a es c)
    (act : List.Forall₂ (Aff n f id) es ds) (small : Half ds) :
    Cnt (cl gs) (Set.range q) c := by
  apply h.transport hq
  have hc := ht Δ M M f hm id Function.injective_id ds act small (by
    intro g _
    rw [Set.range_id]
    exact fun _ => Iff.rfl)
  rwa [Set.range_id] at hc

#print axioms Moves.transport
#print axioms Moves.finish
end Gruppen2048.Fifth.ShortNextSchreier
