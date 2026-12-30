module

public import Gruppen2048.LayerOrbMass

/-! Die Kopfzahl aller k-Ebenen im skalaren Kopplungsraum dient nur
als obere Schranke. Weder ein Surjektivitätspostulat für Kopplungen
noch eine Vollständigkeitsannahme für die transportierten Ebenen ist nötig. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Orb

open Third Third.Wide

variable {d e h k n : ℕ} {I J : Type} {a : I → Frame d e h k} {A : Datum d e h}

abbrev PlanesIn (V : Type) [AddCommMonoid V] [Module F V] (k : ℕ) :=
  {U : Submodule F V // Module.finrank F U = k}

private theorem count_planes (V : Type) [AddCommMonoid V] [Module F V] [Module.Finite F V]
    (k : ℕ) (hk : k ≤ Module.finrank F V) :
    Nat.card (PlanesIn V k) = grass (Module.finrank F V) k := by
  let _ := Module.addCommMonoidToAddCommGroup F (M := V)
  rw [grass,← Interval.planes_id (V := V) k hk]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun U =>
    ⟨fun hu => ⟨Interval.stable_id U,hu⟩,fun h => h.2⟩

abbrev Tops (A : Datum d e h) (k : ℕ) := PlanesIn (allowed A) k

instance finite_tops : Finite (Tops A k) := by
  have : Finite (allowed A) := Subtype.finite
  infer_instance

def inner (b : Next A k) : Module.Dual F (Vec k) →ₗ[F] allowed A :=
  (dual b).codRestrict _ (fun x => plane_le b (LinearMap.mem_range_self _ x))

def top (b : Next A k) : Tops A k := by
  have hi : Function.Injective (inner b) := fun _ _ he =>
    (full_iff_solve _ _).mp b.full (congrArg Prod.fst (congrArg Subtype.val he))
  refine ⟨LinearMap.range (inner b),?_⟩
  rw [LinearMap.finrank_range_of_inj hi,Subspace.dual_finrank_eq,
    Module.finrank_pi,Fintype.card_fin]

theorem top_card (b : Next A k) (hd : Module.finrank F (allowed A) ≤ n) :
    Nat.card (Tops A k) ≤ grass n k :=
  (count_planes (allowed A) k (enough b)).trans_le (grass_mono hd k)

theorem top_link {b c : Next A k} (he : top b = top c) : Link ⟨A,b⟩ ⟨A,c⟩ 1 := by
  apply link_of_le
  rintro _ ⟨f,rfl⟩
  have hx : inner c f ∈ (top b).val := by rw [he]; exact LinearMap.mem_range_self _ _
  obtain ⟨g,hg⟩ := hx
  exact ⟨g,congrArg Subtype.val hg⟩

/-- Einstiegsvariante bei kurzen Listen: alle Unterräume mit ihren
Transporten zum richtigen Block, keine Ordnungen nötig. -/
theorem Above.enumerate [Finite J] (b : J → Next A k)
    (hd : Module.finrank F (allowed A) ≤ n)
    (hm : grass n k ≤ Nat.card J)
    (hs : ∀ i j, Link ⟨A,b i⟩ ⟨A,b j⟩ 1 → i = j)
    (hw : ∀ i, ∃ j P, Link ⟨A,b i⟩ (a j) P) : Above a A := by
  intro r
  have hi : Function.Injective (fun i => top (b i)) :=
    fun i j he => hs i j (top_link he)
  obtain ⟨i,he⟩ := saturate _ hi ((top_card r hd).trans hm) (top r)
  obtain ⟨j,P,hP⟩ := hw i
  exact ⟨j,_,(top_link he).symm.trans hP⟩

/-- Je ein V-Vertreter pro Bahn und eine untere Schranke c für deren
Größe. Link benötigt nur die erste Matrix, daher genügt stab. -/
theorem Above.mass [Fintype J] (b : J → Next A k) (c : J → ℕ)
    (hd : Module.finrank F (allowed A) ≤ n) (hm : grass n k ≤ ∑ i, c i)
    (hs : ∀ i j P, Link ⟨A,b i⟩ ⟨A,b j⟩ P → i = j)
    (hb : ∀ i, c i * Nat.card (stab (⟨A,b i⟩ : Frame d e h k)) ≤ Nat.card A.stabilizer)
    (hw : ∀ i, ∃ j P, Link ⟨A,b i⟩ (a j) P) : Above a A := by
  let r (i : J) (g : A.stabilizer) : Next A k :=
    pull (P := g.val.1) (Q := g.val.2.1) (Z := g.val.2.2) g.property (b i)
  have link (i : J) (g : A.stabilizer) : Link ⟨A,r i g⟩ ⟨A,b i⟩ g.val.1 :=
    pull_link (P := g.val.1) (Q := g.val.2.1) (Z := g.val.2.2) g.property _
  let f (i : J) (g : A.stabilizer) := top (r i g)
  have move (i j : J) (g t : A.stabilizer) (he : f i g = f j t) :
      Link ⟨A,b i⟩ ⟨A,b j⟩ (t.val.1 * g.val.1⁻¹) := by
    have eq : Link ⟨A,r i g⟩ ⟨A,r j t⟩ 1 := top_link he
    simpa only [one_mul] using ((link i g).symm.trans eq).trans (link j t)
  have sep (i j : J) (g t : A.stabilizer) (he : f i g = f j t) : i = j :=
    hs _ _ _ (move _ _ _ _ he)
  have bound (i : J) : c i ≤ Nat.card (Set.range (f i)) := by
    apply orbit_bound (f i) (fun g : A.stabilizer => g.val.1)
      (fun _ _ he => first_inj A (Subtype.ext he))
      (fun t : stab (⟨A,b i⟩ : Frame d e h k) => t.val) _ _ (hb i)
    intro g t he
    exact ⟨⟨_,move _ _ _ _ he.symm⟩,rfl⟩
  intro u
  obtain ⟨i,g,he⟩ := orbit_cover f c sep bound ((top_card u hd).trans hm) (top u)
  obtain ⟨j,P,hP⟩ := hw i
  have hl : Link ⟨A,r i g⟩ ⟨A,u⟩ 1 := top_link he
  exact ⟨j,_,(hl.symm.trans (link i g)).trans hP⟩

#print axioms Above.enumerate
#print axioms Above.mass

end Gruppen2048.Binary.Fourth.Layer.Orb
