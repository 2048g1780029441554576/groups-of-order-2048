module

public import Gruppen2048.PcSpaceBad

/-!
# Schnitt mit einem ausgeschlossenen Unterraum

Die Unterräume festen Rangs zerfallen in solche, die den ganzen
ausgeschlossenen Raum enthalten, solche mit einem echten nichttrivialen
Schnitt und solche mit trivialem Schnitt.
-/

@[expose] public section

namespace Gruppen2048.Binary.Space

variable {A : Type} [Group A] {d : ℕ} {ρ : A →* BasisChange d} {K : Plane d}

theorem Preserves.contains (hp : Preserves ρ K) (a : A) (U W : Plane d)
    (h : ∀ v, v ∈ U ↔ ρ a v ∈ W) : K ≤ U ↔ K ≤ W := by
  constructor
  · intro hu w hw
    obtain ⟨v,rfl⟩ := (ρ a).surjective w
    exact (h v).mp (hu ((hp a v).mpr hw))
  · intro hw v hv
    exact (h v).mpr (hw ((hp a v).mp hv))

theorem Preserves.meet_iff (hp : Preserves ρ K) {xs : List (Vec d)}
    (hx : ∀ f ∈ xs, f ∈ K ∧ f ≠ 0)
    (hc : ∀ v ∈ K, v ≠ 0 → ∃ f ∈ xs, ∃ a : A, ρ a f = v)
    (U : Plane d) : meetsAny ρ xs U ↔ ¬ Disjoint K U := by
  constructor
  · rintro ⟨f,hf,a,ha⟩ hd
    have hz : ρ a f ∈ K ⊓ U := ⟨(hp a f).mp (hx _ hf).1,ha⟩
    rw [disjoint_iff.mp hd, Submodule.mem_bot] at hz
    exact (hx _ hf).2 ((ρ a).injective (hz.trans (map_zero _).symm))
  · intro hn
    by_contra hb
    apply hn
    rw [disjoint_iff]
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hz
    obtain ⟨f,hf,a,rfl⟩ := hc v hv.1 hz
    exact hb ⟨f,hf,a,hv.2⟩

theorem Preserves.any_invariant (hp : Preserves ρ K) {xs : List (Vec d)}
    (hx : ∀ f ∈ xs, f ∈ K ∧ f ≠ 0)
    (hc : ∀ v ∈ K, v ≠ 0 → ∃ f ∈ xs, ∃ a : A, ρ a f = v)
    (a : A) (U W : Plane d) (h : ∀ v, v ∈ U ↔ ρ a v ∈ W) :
    meetsAny ρ xs U ↔ meetsAny ρ xs W := by
  rw [hp.meet_iff hx hc, hp.meet_iff hx hc]
  apply not_congr
  rw [disjoint_iff,disjoint_iff]
  constructor
  · intro he
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨w,rfl⟩ := (ρ a).surjective v
    have hw : w ∈ K ⊓ U := ⟨(hp a w).mpr hv.1,(h w).mpr hv.2⟩
    rw [he,Submodule.mem_bot] at hw
    rw [Submodule.mem_bot,hw,map_zero]
  · intro he
    apply eq_bot_iff.mpr
    intro v hv
    have hw : ρ a v ∈ K ⊓ W := ⟨(hp a v).mp hv.1,(h v).mp hv.2⟩
    rw [he,Submodule.mem_bot] at hw
    exact (ρ a).injective (hw.trans (map_zero _).symm)

theorem Preserves.split_rank (hp : Preserves ρ K) (k : ℕ) {xs : List (Vec d)}
    (hx : ∀ f ∈ xs, f ∈ K ∧ f ≠ 0)
    (hc : ∀ v ∈ K, v ≠ 0 → ∃ f ∈ xs, ∃ a : A, ρ a f = v)
    (hne : K ≠ ⊥) :
    number ρ (fun U => rankOf U = k) =
      number ρ (fun U => rankOf U = k ∧ K ≤ U) +
      (number ρ (fun U => properRank k K U ∧ meetsAny ρ xs U) +
        number ρ (fun U => rankOf U = k ∧ Disjoint K U)) := by
  have he := number_split ρ (fun U => rankOf U = k) (fun U => K ≤ U) hp.contains
  change _ = _ + number ρ (properRank k K) at he
  rw [he,number_split ρ (properRank k K) (meetsAny ρ xs) (hp.any_invariant hx hc)]
  apply congrArg (_ + ·)
  apply congrArg (_ + ·)
  apply number_congr
  intro U
  rw [hp.meet_iff hx hc,not_not]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hr,hd⟩
    exact ⟨⟨hr,fun h => hne ((inf_eq_left.mpr h).symm.trans (disjoint_iff.mp hd))⟩,hd⟩

theorem Preserves.point (hp : Preserves ρ K) (f : Vec d) : Preserves (onPoint ρ f) K :=
  fun a v => hp a.val v

theorem Preserves.point_difference (hp : Preserves ρ K) {f : Vec d} (hf : f ∈ K) (k : ℕ) :
    number (onPoint ρ f) (fun U => properRank k K U ∧ f ∈ U) =
      number (onPoint ρ f) (fun U => rankOf U = k ∧ f ∈ U) -
        number (onPoint ρ f) (fun U => rankOf U = k ∧ K ≤ U) := by
  rw [number_split (onPoint ρ f) (fun U => rankOf U = k ∧ f ∈ U) (fun U => K ≤ U)
    (hp.point f).contains]
  have h₁ : ∀ U : Plane d, ((rankOf U = k ∧ f ∈ U) ∧ K ≤ U) ↔ (rankOf U = k ∧ K ≤ U) :=
    fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 hf⟩,h.2⟩⟩
  rw [number_congr (onPoint ρ f) h₁,Nat.add_sub_cancel_left]
  apply number_congr
  intro U
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

end Gruppen2048.Binary.Space
