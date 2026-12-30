module
public import Gruppen2048.ShortMarkBChain

/-! Direktes Produkt von Primketten und Einschränkung auf die erzeugte Untergruppe. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Γ Δ : Type} [Group Γ] [Group Δ]

def mapP (f : Γ →* Δ) (l : List (Γ × ℕ)) := l.map fun x => (f x.1,x.2)

theorem clP (f : Γ →* Δ) (l : List (Γ × ℕ)) :
    cl ((mapP f l).map Prod.fst) = (cl (l.map Prod.fst)).map f := by
  rw [← cl_map,mapP,List.map_map,List.map_map]; rfl

theorem prim_map (f : Γ →* Δ) : ∀ l : List (Γ × ℕ), Prim l → Prim (mapP f l)
  | [],_ => trivial
  | (g,p)::l,h => by
    refine ⟨prim_map f l h.1,h.2.1,?_,?_⟩
    · change (f g)^p ∈ cl ((mapP f l).map Prod.fst)
      rw [clP,← map_pow]
      exact ⟨_,h.2.2.1,rfl⟩
    · intro k hk
      change k ∈ cl ((mapP f l).map Prod.fst) at hk
      rw [clP] at hk
      obtain ⟨a,ha,rfl⟩ := hk
      obtain ⟨b,c⟩ := h.2.2.2 a ha
      exact ⟨(clP f l).symm ▸ (show f g*f a*(f g)⁻¹ ∈ (cl (l.map Prod.fst)).map f from
        ⟨_,b,by rw [map_mul,map_mul,map_inv]⟩),(clP f l).symm ▸
        (show (f g)⁻¹*f a*f g ∈ (cl (l.map Prod.fst)).map f from ⟨_,c,by rw [map_mul,map_mul,map_inv]⟩)⟩

def joinP (l : List (Γ × ℕ)) (r : List (Δ × ℕ)) :=
  mapP (MonoidHom.inl Γ Δ) l ++ mapP (MonoidHom.inr Γ Δ) r

theorem join_mem (l : List (Γ × ℕ)) (r : List (Δ × ℕ)) (g : Γ × Δ) :
    g ∈ cl ((joinP l r).map Prod.fst) ↔ g.1 ∈ cl (l.map Prod.fst) ∧ g.2 ∈ cl (r.map Prod.fst) := by
  rw [joinP,List.map_append]
  constructor
  · have hl : cl ((mapP (MonoidHom.inl Γ Δ) l).map Prod.fst) ≤
        (cl (l.map Prod.fst)).prod (cl (r.map Prod.fst)) := by
      rw [clP]
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨ha,one_mem _⟩
    have hr : cl ((mapP (MonoidHom.inr Γ Δ) r).map Prod.fst) ≤
        (cl (l.map Prod.fst)).prod (cl (r.map Prod.fst)) := by
      rw [clP]
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨one_mem _,ha⟩
    intro hg
    apply (show cl _ ≤ (cl (l.map Prod.fst)).prod (cl (r.map Prod.fst)) from ?_) hg
    apply (Subgroup.closure_le _).mpr
    intro a ha
    exact (List.mem_append.mp ha).elim (fun h => hl (Subgroup.subset_closure h))
      (fun h => hr (Subgroup.subset_closure h))
  · rintro ⟨ha,hb⟩
    have left : (g.1,1) ∈ cl ((mapP (MonoidHom.inl Γ Δ) l).map Prod.fst) := by
      rw [clP]; exact ⟨_,ha,rfl⟩
    have right : (1,g.2) ∈ cl ((mapP (MonoidHom.inr Γ Δ) r).map Prod.fst) := by
      rw [clP]; exact ⟨_,hb,rfl⟩
    rw [show g = (g.1,(1:Δ)) * ((1:Γ),g.2) by simp]
    exact Subgroup.mul_mem _ (Subgroup.closure_mono (fun _ h => List.mem_append_left _ h) left)
      (Subgroup.closure_mono (fun _ h => List.mem_append_right _ h) right)

theorem prim_join (r : List (Δ × ℕ)) (hr : Prim r) : ∀ l : List (Γ × ℕ), Prim l → Prim (joinP l r)
  | [],_ => prim_map (MonoidHom.inr Γ Δ) r hr
  | (g,p)::l,h => by
    refine ⟨prim_join r hr l h.1,h.2.1,?_,?_⟩
    · apply (join_mem l r ((g,1)^p)).mpr
      change (MonoidHom.fst Γ Δ) ((g,1)^p) ∈ _ ∧ (MonoidHom.snd Γ Δ) ((g,1)^p) ∈ _
      rw [map_pow,map_pow,show MonoidHom.snd Γ Δ (g,1) = 1 from rfl,one_pow]
      exact ⟨h.2.2.1,one_mem _⟩
    · intro k hk
      obtain ⟨a,b⟩ := (join_mem l r k).mp hk
      obtain ⟨c,d⟩ := h.2.2.2 _ a
      refine ⟨(join_mem l r ((g,1)*k*(g,1)⁻¹)).mpr ⟨c,?_⟩,
        (join_mem l r ((g,1)⁻¹*k*(g,1))).mpr ⟨d,?_⟩⟩ <;> simpa using b

theorem restrictP (H : Subgroup Γ) (l : List (Γ × ℕ)) (hp : Prim l) (hc : cl (l.map Prod.fst) = H) :
    ∃ r : List (H × ℕ), mapP H.subtype r = l ∧ Prim r ∧ cl (r.map Prod.fst) = ⊤ := by
  let r := l.attach.map fun t => ((⟨t.val.1,by
    rw [← hc]; exact Subgroup.subset_closure (List.mem_map_of_mem t.property)⟩ : H),t.val.2)
  have he : mapP H.subtype r = l := by
    rw [mapP,show r = _ from rfl,List.map_map]
    change l.attach.map Subtype.val = l
    exact (show l.attach.map (fun x => id x.val) = l.map id from List.attach_map_val).trans (List.map_id l)
  have hr : cl (([] : List (H × ℕ)).map Prod.fst) = H.subtype.ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr H.subtype_injective]; simp [cl]
  obtain ⟨a,b⟩ := Prim.lift H.subtype [] trivial hr r (show Prim (mapP H.subtype r) by rw [he]; exact hp)
  rw [List.append_nil] at a b
  refine ⟨r,he,a,(Subgroup.eq_top_iff' _).mpr fun g => (b g).mpr ?_⟩
  change H.subtype g ∈ cl ((mapP H.subtype r).map Prod.fst)
  rw [he,hc]
  exact g.property

#print axioms prim_join
#print axioms restrictP
end Gruppen2048.Fifth.ShortMark
