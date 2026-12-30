module
public import Gruppen2048.ShortNextSchreier

/-! Die Stufe darf auch innerhalb einer früheren Faser liegen.
Für die Projektion wird Äquivarianz nur auf S und nur für die aktuelle
Untergruppe verlangt. Trennung und Abdeckung testen die endlichen Listen. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextSchreier
open State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536

structure Branch (Γ Y : Type) where
  y : Y
  ts : List Γ
  ss : List Γ
  count : ℕ

variable {Γ X Y : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
variable {gs : List Γ} {S : Set X} {π : X → Y}

structure Cut (gs : List Γ) (S : Set X) (π : X → Y) : Prop where
  stable : ∀ g ∈ cl gs, ∀ x ∈ S, g • x ∈ S
  map : ∀ g ∈ cl gs, ∀ x ∈ S, π (g • x) = g • π x

def Branch.hit (p : Branch Γ Y) (z : Y) := ∃ t ∈ p.ts, t • p.y = z
def Branch.fiber (p : Branch Γ Y) (S : Set X) (π : X → Y) := {x | x ∈ S ∧ π x = p.y}

theorem Cut.single (C : Cut gs S π) {p : Branch Γ Y} (h : Sheet gs p.y p.ts p.ss)
    (hc : Cnt (cl p.ss) (p.fiber S π) p.count) :
    Cnt (cl gs) {x | x ∈ S ∧ p.hit (π x)} p.count := by
  rw [h.stabilizer] at hc
  apply Cnt.shrink hc
  · rintro x ⟨hx,he⟩
    exact ⟨hx,1,h.root,by rw [one_smul,he]⟩
  · rintro g hg x ⟨hx,he⟩ ⟨_,hk⟩
    change g • p.y = p.y
    rw [C.map g hg x hx,he] at hk
    exact hk
  · rintro x ⟨hx,t,ht,he⟩
    have hm := h.paths t ht
    refine ⟨t⁻¹ • x,⟨C.stable _ (inv_mem hm) x hx,?_⟩,t,hm,smul_inv_smul _ _⟩
    rw [C.map _ (inv_mem hm) x hx,← he,inv_smul_smul]

theorem Cut.combine (C : Cut gs S π) (l : List (Branch Γ Y))
    (ok : ∀ p ∈ l, Sheet gs p.y p.ts p.ss)
    (sep : l.Pairwise (fun p q => ¬p.hit q.y))
    (cnt : ∀ p ∈ l, Cnt (cl p.ss) (p.fiber S π) p.count) :
    Cnt (cl gs) {x | x ∈ S ∧ ∃ p ∈ l, p.hit (π x)} (l.map Branch.count).sum := by
  induction l with
  | nil =>
    exact ⟨[],rfl,fun _ h => absurd h List.not_mem_nil,.nil,
      fun _ ⟨_,_,h,_⟩ => absurd h List.not_mem_nil⟩
  | cons p l ih =>
    rw [List.pairwise_cons] at sep
    rw [List.map_cons,List.sum_cons]
    have h := ok p List.mem_cons_self
    refine (C.single (p := p) h (cnt _ List.mem_cons_self)).union
      (ih (fun q hq => ok q (List.mem_cons_of_mem _ hq)) sep.2
        (fun q hq => cnt q (List.mem_cons_of_mem _ hq))) ?_ ?_ ?_
    · intro x
      constructor
      · rintro ⟨hx,q,hq,he⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inl ⟨hx,he⟩
        · exact .inr ⟨hx,q,hq,he⟩
      · rintro (⟨hx,he⟩ | ⟨hx,q,hq,he⟩)
        · exact ⟨hx,p,List.mem_cons_self,he⟩
        · exact ⟨hx,q,List.mem_cons_of_mem _ hq,he⟩
    · rintro x ⟨_,t,ht,he⟩ ⟨_,q,hq,u,hu,hu'⟩
      have hq' := ok q (List.mem_cons_of_mem _ hq)
      apply sep.1 q hq
      apply (h.orbit _).mp
      refine ⟨u⁻¹*t,mul_mem (inv_mem (hq'.paths u hu)) (h.paths t ht),?_⟩
      rw [mul_smul,he,← hu',inv_smul_smul]
    · rintro g hg x ⟨hx,t,ht,he⟩
      refine ⟨C.stable g hg x hx,(h.orbit _).mp ⟨g*t,mul_mem hg (h.paths t ht),?_⟩⟩
      rw [mul_smul,he,C.map g hg x hx]

theorem Cut.count (C : Cut gs S π) (l : List (Branch Γ Y))
    (ok : ∀ p ∈ l, Sheet gs p.y p.ts p.ss)
    (sep : l.Pairwise (fun p q => ¬p.hit q.y))
    (cover : ∀ x ∈ S, ∃ p ∈ l, p.hit (π x))
    (cnt : ∀ p ∈ l, Cnt (cl p.ss) (p.fiber S π) p.count) :
    Cnt (cl gs) S (l.map Branch.count).sum := by
  have he : {x | x ∈ S ∧ ∃ p ∈ l, p.hit (π x)} = S :=
    Set.ext fun x => ⟨fun h => h.1,fun hx => ⟨hx,cover x hx⟩⟩
  have t := C.combine l ok sep cnt
  rwa [he] at t

#print axioms Cut.single
#print axioms Cut.count
end Gruppen2048.Fifth.ShortNextSchreier
