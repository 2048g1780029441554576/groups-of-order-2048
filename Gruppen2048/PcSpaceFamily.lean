module

public import Gruppen2048.PcSpaceTotals
public import Gruppen2048.PcSpaceQuotient
public import Gruppen2048.PcSpaceSubgroup
public import Gruppen2048.PcSpaceAverage
public import Gruppen2048.PcSpaceLabels
public import Gruppen2048.PcFrameRoute

/-! Die nachgeprüften Permutationen und Wege liefern die Gruppe, über die
wir die vier Fixpunktsummen mitteln. -/

@[expose] public section

namespace Gruppen2048.Binary.Space

open Gruppen2048.PC.Plane

variable {e d n : ℕ} {ms gens : List (List ℕ)} {route : List (ℕ × ℕ)}

def permutes (T : Fin n → Vec d →ₗ[F] Vec d) (U : Vec d →ₗ[F] Vec d) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i, (T i).comp U = T (σ i)

theorem permutes.id (T : Fin n → Vec d →ₗ[F] Vec d) : permutes T LinearMap.id :=
  ⟨Equiv.refl _,fun _ => rfl⟩

theorem permutes.comp {T : Fin n → Vec d →ₗ[F] Vec d} {U V : Vec d →ₗ[F] Vec d}
    (hu : permutes T U) (hv : permutes T V) : permutes T (U.comp V) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  refine ⟨u.trans v,fun i => ?_⟩
  change ((T i).comp U).comp V = T (v (u i))
  rw [hu,hv]

structure FamilyCert (e n : ℕ) (ms gens : List (List ℕ)) (route : List (ℕ × ℕ)) : Prop where
  pos : 0 < n
  len : ms.length = n
  valid : ms.all (validLine e) = true
  start : ms[0]! = (List.range (e+1)).map (fun i => 2^i)
  genlen : ∀ g ∈ gens, g.length = e+1
  path : routeCheck n ms gens route = true
  right : ∀ g ∈ gens, ∃ p q, rightCheck n ms g p q = true

namespace FamilyCert

variable (h : FamilyCert e n ms gens route)
include h

theorem identity : bitMap (e+1) ms[0]! = LinearMap.id := by
  rw [h.start,bitMap_ident]

theorem has_id : ∃ i, family (e+1) n ms i = LinearMap.id :=
  ⟨⟨0,h.pos⟩,h.identity⟩

theorem matrices : ms.all (matrixValid (e+1)) = true := by
  exact List.all_eq_true.mpr (fun x hx => (validLine_spec (List.all_eq_true.mp h.valid x hx)).1)

theorem line (i : Fin n) : validLine e ms[i.val]! = true := by
  exact List.all_eq_true.mp h.valid _ (route_entry_mem (h.len.symm ▸ i.isLt : i.val < ms.length))

theorem perm_gen {g : List ℕ} (hg : g ∈ gens) :
    permutes (family (e+1) n ms) (bitMap (e+1) g) := by
  obtain ⟨p,q,hpq⟩ := h.right g hg
  exact rightCheck_perm h.len h.matrices (h.genlen _ hg) hpq

theorem perm_all (j : Fin n) :
    permutes (family (e+1) n ms) (family (e+1) n ms j) :=
  route_induct_comp h.len h.matrices h.genlen h.identity h.path
    (permutes (family (e+1) n ms)) (permutes.id _)
    (fun _ _ => permutes.comp) (fun _ hg => h.perm_gen hg) j

theorem inj (i : Fin n) : Function.Injective (family (e+1) n ms i) :=
  perm_injective h.has_id (h.perm_all i)

theorem fixes (a : rightGroup (family (e+1) n ms)) : a.val (unit 0) = unit 0 := by
  obtain ⟨i,hi⟩ := rightGroup_rep _ h.has_id a
  exact encodes_fixed hi (h.line i)

end FamilyCert

theorem sum_from_list (f : Fin n → ℕ) (g : List ℕ → ℕ)
    (hl : ms.length = n) (h : ∀ i, f i = g ms[i.val]!) :
    (∑ i, f i) = (ms.map g).sum := by
  subst n
  rw [← sum_matrix_entries]
  exact Finset.sum_congr rfl (fun i _ => h i)

end Gruppen2048.Binary.Space
