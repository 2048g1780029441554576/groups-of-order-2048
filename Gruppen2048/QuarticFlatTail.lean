module

public import Gruppen2048.QuarticFlatStrong

/-! The series of the induced group over a class-two quotient. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Base.Projection

open Third

open scoped commutatorElement

variable {d e : ℕ} {a : Base d e} {G H : Type} [Group G] [Group H]
variable (b : Projection a G)

theorem reaches {j} (r : Reads b j) (hn : a.Strong j) :
    ∃ t, b.z 1 t ∈ series G 2 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := b.noncommute r hn
  by_contra! h
  have hc (g : G) : Commute (g^2) y := by
    have hh : ⁅g,y⁆ ∈ series G 2 := by
      rw [series_succ 1,Subgroup.commutator_comm]
      exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hy)
    obtain ⟨i,t,he⟩ := b.cover _ (b.upper hh)
    rcases scalar_cases i with rfl|rfl
    · have h1 : g*y = b.z 0 t * (y*g) := by
        rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul,mul_assoc] at he
        exact he
      change g^2 * y = y * g^2
      rw [sq,mul_assoc,h1,← mul_assoc g (b.z _ _),b.central,mul_assoc,← mul_assoc g y,h1,
        mul_assoc,b.add_right,tensor_add_self,tensor_add_self,b.identity,one_mul,mul_assoc]
    exact (h t (he ▸ hh)).elim
  apply hxy
  clear hxy
  rw [series_one_eq] at hx
  induction hx using Subgroup.closure_induction with
  | mem u hu => obtain ⟨v,rfl⟩ := hu; exact hc v
  | one => exact Commute.one_left _
  | mul u v _ _ hu hv => exact hu.mul_left hv
  | inv u _ hu => exact hu.inv_left

theorem last {j} (r : Reads b j) (hn : a.Strong j) (t : F) : b.z 0 t ∈ series G 3 := by
  obtain ⟨v,hv⟩ := b.reaches r hn
  obtain ⟨w,_,hw⟩ := a.cosets
  obtain ⟨x,hx⟩ := b.surj (w t)
  have he : ⁅x,b.z 1 v⁆ ∈ series G 3 := by
    rw [series_succ 2,Subgroup.commutator_comm]
    exact Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hv)
  rwa [b.tail_comm,hx,hw,mul_one] at he

theorem kernel {j} (r : Reads b j) (hn : a.Strong j) : b.p.ker = series G 2 := by
  refine le_antisymm ?_ b.upper
  intro x hx
  obtain ⟨i,t,rfl⟩ := b.cover x hx
  have he (v) : b.z 0 v ∈ series G 2 := series_antitone (by decide +kernel : 2 ≤ 3) (b.last r hn v)
  rcases scalar_cases i with rfl|rfl
  · exact he t
  obtain ⟨v,hv⟩ := b.reaches r hn
  have hh := (series G 2).mul_mem hv (he (v+t))
  rwa [b.add,add_zero,← add_assoc,tensor_add_self,zero_add] at hh

theorem factor_card {j} (r : Reads b j) (hn : a.Strong j) (i : ℕ) (hi : i ≤ 2) :
    Nat.card (series G i) = Nat.card (series a.Q i) * 4 := by
  have he (x : series a.Q i) : ∃ y : series G i, b.p y = x.val := by
    have h : x.val ∈ (series G i).map b.p := by rw [series_map b.p b.surj]; exact x.property
    obtain ⟨u,hu,hh⟩ := Subgroup.mem_map.mp h
    exact ⟨⟨u,hu⟩,hh⟩
  choose f hf using he
  have hz (u v) : b.z u v ∈ series G i := series_antitone hi
    (by rw [← b.kernel r hn]; exact b.ker _ _)
  let g : (series a.Q i) × F × F → series G i := fun x =>
    ⟨b.z x.2.1 x.2.2 * (f x.1).val,(series G i).mul_mem (hz _ _) (f _).property⟩
  have hg (x) : b.p (g x) = x.1.val := by simp only [g,map_mul,b.ker,hf,one_mul]
  have hi' : Function.Injective g := by
    rintro ⟨x,u,v⟩ ⟨y,k,t⟩ h
    obtain rfl : x = y := Subtype.ext ((hg _).symm.trans ((congrArg (fun z => b.p z.val) h).trans (hg _)))
    have hh := b.inj (mul_right_cancel (congrArg Subtype.val h))
    exact Prod.ext rfl (Prod.ext hh.1 hh.2)
  have hs : Function.Surjective g := by
    intro x
    let y : series a.Q i := ⟨b.p x,by rw [← series_map b.p b.surj]; exact Subgroup.mem_map_of_mem _ x.property⟩
    obtain ⟨u,v,h⟩ := b.fibres (x := x.val) (hf y).symm
    exact ⟨(y,u,v),Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective g ⟨hi',hs⟩),Nat.card_prod,Nat.card_prod,Nat.card_zmod]

theorem shape {j} (r : Reads b j) (hn : a.Strong j) : PC.HasShape G [d,e,1,1] := by
  have hs := PC.twist_shape a.S
  intro i
  match i with
  | 0 | 1 | 2 =>
    rw [b.factor_card r hn _ (by decide +kernel),hs]
    simp only [List.drop_succ_cons,List.drop_zero,List.drop_nil,List.sum_cons,List.sum_nil,
      add_zero,← add_assoc,pow_succ]
    ring
  | 3 =>
    let f : F → series G 3 := fun t => ⟨b.z 0 t,b.last r hn t⟩
    have hi : Function.Injective f := fun _ _ h => (b.inj (congrArg Subtype.val h)).2
    have ho : Function.Surjective f := by
      intro x
      obtain ⟨t,ht⟩ := b.tail_last x.property
      exact ⟨t,Subtype.ext ht.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,ho⟩),Nat.card_zmod]
    rfl
  | k+4 => simp [series_stays (Nat.le_add_left _ _) b.fourth]

end Gruppen2048.Binary.Fourth.Flat.Base.Projection
