module
public import Gruppen2048.FlatVNeed
public import Gruppen2048.FlatVShape

@[expose] public section
namespace Gruppen2048.Flat.V
open scoped commutatorElement
open Binary Chain PC
set_option maxHeartbeats 6000000
set_option Elab.async false

open L LastPair ThirdSingle
variable {i : Index} {p : Triple i.N} {G : Type} [Group G]

theorem image_mem {j : i.N →* G} (hj : Function.Injective j) {D : Subgroup i.N}
    {E : Subgroup G} (he : D.map j = E) {k : i.N} : j k ∈ E ↔ k ∈ D := by
  rw [← he]
  exact ⟨by rintro ⟨a,ha,h⟩;rwa [← hj h],fun h => ⟨_,h,rfl⟩⟩

theorem upper_back {j : i.N →* G} (hj : Function.Injective j)
    (h₁ : i.phi.map j = series G 1)
    (h₂ : ∀ n : ℕ, 2 ≤ n → n ≤ 6 → (i.floor n).map j = series G n)
    {x : G} {s : Step i.N} (h : Stamp j x s) : Mild s := by
  have move {n} {D E : Subgroup i.N} (hd : D.map j = series G n)
      (he : E.map j = series G (n+1)) : Quiet s.α D E := by
    intro k hk
    apply (image_mem hj he).mp
    rw [← h.bracket,← commutatorElement_inv]
    exact inv_mem (br_mem ((image_mem hj hd).mpr hk) x)
  constructor
  · intro k
    have hh := (image_mem hj h₁ (k:=s.α k*k⁻¹)).mp (by rw [← h.bracket];exact comm_mem _ _)
    change Index.odd _ = false at hh
    have hi := Index.odd_mulN k k⁻¹
    rw [mul_inv_cancel,show Index.odd (1 : i.N) = false from o1 _] at hi
    rw [Index.odd_mulN] at hh
    revert hi hh
    generalize Index.odd k = a
    generalize Index.odd k⁻¹ = b
    generalize Index.odd (s.α k) = c
    cases a <;> cases b <;> cases c <;> decide
  · exact move h₁ (h₂ 2 (by decide) (by decide))
  exact fun n hn hl => move (h₂ n hn (by omega)) (h₂ _ (by omega) hl)

theorem necessary [Finite G] (hg : Shape G 4 3 2) {j : i.N →* G} (hj : Function.Injective j)
    (hb : j i.b ∈ series G 1) (hh : j i.H ∈ series G 1)
    {x y z : G} (h : p.Fits j x y z) (hs : Function.Surjective h.hom) : Valid p := by
  have h₁ : i.phi.map j = series G 1 := by
    apply Subgroup.eq_of_le_of_card_ge (phi_lower hb hh)
    rw [hg.size,Index.card_image j hj,i.card_phi];exact le_rfl
  have h₂ (n) (hn : 2 ≤ n) (hl : n ≤ 6) : (i.floor n).map j = series G n := by
    apply Subgroup.eq_of_le_of_card_ge (floor_lower hb n hn hl)
    rw [hg.size,Index.card_image j hj,i.size_floor n hn hl]
    interval_cases n <;> exact le_rfl
  have reg : Regular p := ⟨upper_back hj h₁ h₂ h.one,upper_back hj h₁ h₂ h.two,
    upper_back hj h₁ h₂ h.three,fun k hk => (image_mem hj h₁).mp (row_mem h k hk)⟩
  have hc : Nat.card p.M = Nat.card G := by
    have hi := hg.size 0
    rw [series_zero,Subgroup.card_top] at hi
    rw [p.card,i.size,hi];rfl
  have hb' (a) (ha : j a ∈ series G 1) : p.inc a ∈ series p.M 1 := by
    rw [← h.base a,← series_map h.hom hs] at ha
    obtain ⟨b,hb,hb'⟩ := ha
    rwa [← ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,hc⟩).1 hb']
  exact ⟨reg,reg.full (hb' _ hb) (hb' _ hh)⟩

theorem characterization [Finite G] : Shape G 4 3 2 ↔
    ∃ (i : Index) (t : Triple i.N), Valid t ∧ Nonempty (t.M ≃* G) := by
  constructor
  · intro hg
    obtain ⟨p,d,i,c,a,hc,_⟩ := coordinates hg
    obtain ⟨t,ht⟩ := triple_of c.j c.inj (by rw [hc];exact p.core_le)
      (a.s (axes 0)) (a.s (axes 1)) (a.s (axes 2))
    have hs := fit_surj ht a.proj (hc.trans a.ker.symm) (a.lift _) (a.lift _) (a.lift _)
    have hv := necessary hg c.inj (by rw [c.jb];exact p.hw) (by rw [c.jH];exact d.mem) ht hs
    have he : Nat.card t.M = Nat.card G := by
      have hh := hg.size 0
      rw [series_zero,Subgroup.card_top] at hh
      rw [t.card,i.size,hh];rfl
    exact ⟨i,t,hv,⟨MulEquiv.ofBijective ht.hom
      ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,he⟩)⟩⟩
  rintro ⟨i,t,h,⟨e⟩⟩
  exact h.shape.iso e
end Gruppen2048.Flat.V
