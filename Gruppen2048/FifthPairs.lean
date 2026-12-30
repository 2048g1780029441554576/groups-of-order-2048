module

public import Gruppen2048.FifthModel
public import Gruppen2048.FifthAuto

/-! Alle verträglichen Paare (α,ν): Pc-Folge der Automorphismen und die vier Kernautomorphismen. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC Descent

/-! ### Pc-Folgen -/

/-- Quadrat und Konjugierte im Rest: Index höchstens zwei. -/
theorem half_cons {Γ : Type} [Group Γ] {x : Γ} {l : List Γ} (hl : Half l) (h2 : x*x ∈ cl l)
    (hc : ∀ y ∈ l, x*y*x⁻¹ ∈ cl l) : Half (x::l) := by
  refine ⟨hl,?_⟩
  set H := cl l
  have conj : ∀ y ∈ H, x*y*x⁻¹ ∈ H := by
    intro y hy
    have : H ≤ H.comap (MulAut.conj x).toMonoidHom := (Subgroup.closure_le _).mpr fun z hz => hc z hz
    exact this hy
  have hinv : ∀ y ∈ H, x⁻¹*y*x ∈ H := by
    intro y hy
    have : x⁻¹*y*x = (x*x)⁻¹ * (x*y*x⁻¹) * (x*x) := by group
    rw [this]
    exact H.mul_mem (H.mul_mem (H.inv_mem h2) (conj y hy)) h2
  intro g hg
  refine Subgroup.closure_induction (p := fun g _ => g ∈ H ∨ x⁻¹*g ∈ H) ?_ ?_ ?_ ?_ hg
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · right; simp
    · left; exact Subgroup.subset_closure hy
  · left; exact H.one_mem
  · rintro a b - - (ha | ha) (hb | hb)
    · left; exact H.mul_mem ha hb
    · right
      have : x⁻¹*(a*b) = (x⁻¹*a*x)*(x⁻¹*b) := by group
      rw [this]; exact H.mul_mem (hinv a ha) hb
    · right; rw [← mul_assoc]; exact H.mul_mem ha hb
    · left
      have : a*b = (x*(x⁻¹*a)*x⁻¹)*(x*x)*(x⁻¹*b) := by group
      rw [this]; exact H.mul_mem (H.mul_mem (conj _ ha) h2) hb
  · rintro a - (ha | ha)
    · left; exact H.inv_mem ha
    · right
      have : x⁻¹*a⁻¹ = (x*x)⁻¹ * (x*(x⁻¹*a)⁻¹*x⁻¹) := by group
      rw [this]; exact H.mul_mem (H.inv_mem h2) (conj _ (H.inv_mem ha))

variable {Q : Type} [Group Q] {rs : Code} {xs : List Q}

/-- Relationen der Pc-Folge auf Bildern: w₀ für das Quadrat, dann je Rest y ein Wort w mit x y = w x. -/
def chainOk (rs : Code) : List (List ℕ) → List (List (List ℕ)) → Bool
  | [],[] => true
  | x::l,ws::wss => chainOk rs l wss && Nat.beq ws.length (l.length+1) &&
      (ws.all fun w => w.all (Nat.blt · l.length)) &&
      (x.map (PC.eval (PC.mul rs) x) == imgs rs l (ws.getD 0 [])) &&
      (List.range l.length).all fun i =>
        (l.getD i []).map (PC.eval (PC.mul rs) x) == x.map (PC.eval (PC.mul rs) (imgs rs l (ws.getD (i+1) [])))
  | _,_ => false

theorem images_mul (hp : PC.Presents rs xs) {α β : Q ≃* Q} {a b : List ℕ} (ha : xs.map α = a.map (PC.word xs))
    (hb : xs.map β = b.map (PC.word xs)) : xs.map (α*β : Q ≃* Q) = (b.map (PC.eval (PC.mul rs) a)).map (PC.word xs) := by
  have h1 : xs.map (α*β : Q ≃* Q) = (xs.map β).map α := by rw [List.map_map]; rfl
  rw [h1,hb,List.map_map,List.map_map]
  refine List.map_congr_left fun n _ => ?_
  simp only [Function.comp_apply]
  rw [Relations.word_eval hp.rels,← ha]
  exact (PC.word_map α.toMonoidHom xs n).symm

theorem images_ext (hp : PC.Presents rs xs) {α β : Q ≃* Q} (h : xs.map α = xs.map β) : α = β :=
  MulEquiv.toMonoidHom_injective (hp.hom_ext_map h)

/-- Eine Untergruppe von Automorphismen und eine Liste ihrer Elemente mit Bildern S. -/
theorem chain_half (hp : PC.Presents rs xs) (H : Subgroup (Q ≃* Q)) : ∀ (S : List (List ℕ)) (wss : List (List (List ℕ)))
    (l : List H), List.Forall₂ (fun s α => xs.map α.1 = s.map (PC.word xs)) S l → chainOk rs S wss = true → Half l
  | [],_,[],_,_ => trivial
  | s::S,[],_::_,_,h => by simp [chainOk] at h
  | s::S,ws::wss,α::l,.cons hα hl,h => by
    simp only [chainOk,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
    have h2 := Nat.eq_of_beq_eq_true h2
    have hlen := hl.length_eq
    have hm : ∀ t ∈ S, ∃ β ∈ (cl l).map H.subtype, xs.map β = t.map (PC.word xs) := by
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ht
      exact ⟨l[i]'(hlen ▸ hi),⟨_,Subgroup.subset_closure (List.getElem_mem _),rfl⟩,
        (List.forall₂_iff_get.mp hl).2 i hi (hlen ▸ hi)⟩
    have hword (w : List ℕ) (hw : w ∈ ws) : ∃ β ∈ (cl l).map H.subtype, xs.map β = (imgs rs S w).map (PC.word xs) :=
      imgs_mem hp S _ hm w fun i hi => by
        have := List.all_eq_true.mp (List.all_eq_true.mp h3 w hw) i hi
        exact Nat.blt_eq.mp this
    have hget (i : ℕ) (hi : i < ws.length) : ws.getD i [] ∈ ws := by
      simp [List.getD_eq_getElem?_getD,hi]
    refine half_cons (chain_half hp H S wss l hl h1) ?_ ?_
    · obtain ⟨β,⟨γ,hγ,rfl⟩,hb⟩ := hword _ (hget 0 (by omega))
      have : α*α = γ := Subtype.ext (images_ext hp (by
        change xs.map (α.1*α.1 : Q ≃* Q) = xs.map γ.1
        rw [images_mul hp hα hα,h4]; exact hb.symm))
      rw [this]; exact hγ
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
      have hi' : i < S.length := hlen ▸ hi
      obtain ⟨β,⟨γ,hγ,rfl⟩,hb⟩ := hword _ (hget (i+1) (by omega))
      have h6 := beq_iff_eq.mp (List.all_eq_true.mp h5 i (List.mem_range.mpr hi'))
      have hli : xs.map l[i].1 = S[i].map (PC.word xs) := (List.forall₂_iff_get.mp hl).2 i hi' hi
      have hs : S.getD i [] = S[i] := by simp [List.getD_eq_getElem?_getD,hi']
      rw [hs] at h6
      have : α*l[i] = γ*α := Subtype.ext (images_ext hp (by
        change xs.map (α.1*l[i].1 : Q ≃* Q) = xs.map (γ.1*α.1 : Q ≃* Q)
        rw [images_mul hp hα hli,h6]
        exact (images_mul hp hb hα).symm))
      rw [this,mul_inv_cancel_right]; exact hγ

/-! ### Der Kernanteil -/

variable {φ : Q →* AddAut K}

/-- Automorphismen, unter denen die Wirkung unverändert bleibt. -/
def keepers (φ : Q →* AddAut K) : Subgroup (Q ≃* Q) where
  carrier := {α | ∀ x, φ (α x) = φ x}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb x := (ha (b x)).trans (hb x)
  inv_mem' {a} ha x := by have := ha (a.symm x); rw [a.apply_symm_apply] at this; exact this.symm

/-- Kernautomorphismus zu zwei Schaltern. -/
def nu (g : Bool × Bool) : AddAut K :=
  { toFun := actA g
    invFun := actA g
    left_inv := by obtain ⟨c,h⟩ := g; revert c h; decide
    right_inv := by obtain ⟨c,h⟩ := g; revert c h; decide
    map_add' := (actA g).map_add }

theorem nu_comm (g h : Bool × Bool) (a : K) : actA g (actA h a) = actA h (actA g a) := by
  revert g h a; decide

/-- Jeder Wert von φ ist ein Schalterpaar. -/
def Switched (φ : Q →* AddAut K) : Prop := ∀ x, ∃ g, ∀ a, φ x a = actA g a

def up (φ : Q →* AddAut K) : keepers φ →* pairs φ where
  toFun α := ⟨(α.1,1),fun x a => by
    change φ x a = φ (α.1 x) a
    rw [α.2 x]⟩
  map_one' := rfl
  map_mul' _ _ := by apply Subtype.ext; exact Prod.ext rfl (one_mul _).symm

def core (hφ : Switched φ) (g : Bool × Bool) : pairs φ := ⟨(1,nu g),fun x a => by
  obtain ⟨h,hh⟩ := hφ x
  change actA g (φ x a) = φ x (actA g a)
  rw [hh,hh,nu_comm]⟩

/-! ### Zusammensetzen -/

theorem split_closure {Γ Δ : Type} [Group Γ] [Group Δ] (f : Γ →* Δ) (m : List Δ)
    (hm : ∀ y ∈ m, ∀ a, Commute (f a) y) (l : List Γ) :
    ∀ h ∈ cl (l.map f ++ m), ∃ a ∈ cl l, ∃ n ∈ cl m, h = f a * n := by
  have hm' : ∀ n ∈ cl m, ∀ a, Commute (f a) n := by
    intro n hn a
    refine Subgroup.closure_induction (p := fun n _ => Commute (f a) n) (fun y hy => hm y hy a)
      (Commute.one_right _) (fun _ _ _ _ h1 h2 => h1.mul_right h2) (fun _ _ h => h.inv_right) hn
  intro h hh
  refine Subgroup.closure_induction (p := fun h _ => ∃ a ∈ cl l, ∃ n ∈ cl m, h = f a * n) ?_ ?_ ?_ ?_ hh
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact ⟨a,Subgroup.subset_closure ha,1,one_mem _,(mul_one _).symm⟩
    · exact ⟨1,one_mem _,y,Subgroup.subset_closure hy,by rw [map_one,one_mul]⟩
  · exact ⟨1,one_mem _,1,one_mem _,by rw [map_one,one_mul]⟩
  · rintro _ _ - - ⟨a,ha,n,hn,rfl⟩ ⟨b,hb,k,hk,rfl⟩
    exact ⟨a*b,mul_mem ha hb,n*k,mul_mem hn hk,by
      rw [map_mul,mul_assoc,← mul_assoc n,← (hm' n hn b).eq]; simp only [mul_assoc]⟩
  · rintro _ - ⟨a,ha,n,hn,rfl⟩
    exact ⟨a⁻¹,inv_mem ha,n⁻¹,inv_mem hn,by
      rw [mul_inv_rev,map_inv]; exact ((hm' n hn a).inv_inv.eq).symm⟩

theorem half_append {Γ Δ : Type} [Group Γ] [Group Δ] (f : Γ →* Δ) (m : List Δ) (h2 : Half m)
    (hm : ∀ y ∈ m, ∀ a, Commute (f a) y) : ∀ l : List Γ, Half l → Half (l.map f ++ m)
  | [],_ => h2
  | x::l,h => by
    refine ⟨half_append f m h2 hm l h.1,fun g hg => ?_⟩
    obtain ⟨a,ha,n,hn,rfl⟩ := split_closure f m hm (x::l) g hg
    have hin (b : Γ) (hb : b ∈ cl l) : f b * n ∈ cl (l.map f ++ m) := by
      refine mul_mem ?_ (Subgroup.closure_mono (fun y hy => List.mem_append_right _ hy) hn)
      have : cl l ≤ (cl (l.map f ++ m)).comap f := (Subgroup.closure_le _).mpr fun y hy =>
        Subgroup.subset_closure (List.mem_append_left _ (List.mem_map_of_mem hy))
      exact this hb
    refine (h.2 a ha).imp (hin a) fun hb => ?_
    have := hin _ hb
    rwa [map_mul,map_inv,mul_assoc] at this

/-- Die Wirkung hat nur die Werte 1 und 1+δ, beide kommen vor. -/
def Plain (φ : Q →* AddAut K) : Prop :=
  (∀ x, ∃ b, ∀ a, φ x a = actA (false,b) a) ∧ ∃ x, ∀ a, φ x a = actA (false,true) a

theorem Plain.switched (h : Plain φ) : Switched φ := fun x =>
  let ⟨b,hb⟩ := h.1 x; ⟨(false,b),hb⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem nu_flags (ν : AddAut K) (b : Bool) (h : ∀ a, ν (actA (false,true) a) = actA (false,b) (ν a)) :
    ∃ g, ∀ a, ν a = actA g a := by
  have hν (a : K) : ν a = a.1.val • ν (1,0) + a.2.val • ν (0,1) := by
    rw [← map_nsmul,← map_nsmul,← map_add]
    congr 1
    revert a; decide
  have key : ∀ (b : Bool) (p q : K), q + q = 0 →
      (∀ a : K, (actA (false,true) a).1.val • p + (actA (false,true) a).2.val • q =
        actA (false,b) (a.1.val • p + a.2.val • q)) → (∀ a : K, a.1.val • p + a.2.val • q = 0 → a = 0) →
      ∃ g, ∀ a : K, a.1.val • p + a.2.val • q = actA g a := by decide +kernel
  obtain ⟨g,hg⟩ := key b (ν (1,0)) (ν (0,1)) (by rw [← map_add]; exact map_zero ν) (fun a => by rw [← hν,← hν]; exact h a)
    (fun a ha => by rw [← hν] at ha; exact ν.injective (ha.trans (map_zero ν).symm))
  exact ⟨g,fun a => (hν a).trans (hg a)⟩

theorem act_eq_iff (b c : Bool) : (∀ a : K, actA (false,b) a = actA (false,c) a) ↔ b = c := by
  revert b c; decide

/-- Jedes verträgliche Paar zerfällt. -/
theorem pair_split (hφ : Plain φ) (g : pairs φ) :
    ∃ (α : keepers φ) (h : Bool × Bool), g = up φ α * core hφ.switched h := by
  obtain ⟨x,hx⟩ := hφ.2
  obtain ⟨b,hb⟩ := hφ.1 (g.1.1 x)
  obtain ⟨h,hh⟩ := nu_flags g.1.2 b fun a => by
    rw [← hx,pair_eq,hb]
  refine ⟨⟨g.1.1,fun y => ?_⟩,h,?_⟩
  · obtain ⟨c,hc⟩ := hφ.1 y
    ext1 a
    obtain ⟨a,rfl⟩ := g.1.2.surjective a
    rw [← pair_eq,hc,hc,hh,hh,nu_comm]
  · apply Subtype.ext
    refine Prod.ext (mul_one _).symm ?_
    change g.1.2 = 1 * nu h
    rw [one_mul]; exact AddEquiv.ext hh

/-- Pc-Folge aller verträglichen Paare. -/
def pairList (hφ : Switched φ) (l : List (keepers φ)) : List (pairs φ) :=
  l.map (up φ) ++ [core hφ (true,false),core hφ (false,true)]

theorem core_mul (hφ : Switched φ) (g h k : Bool × Bool) (hk : ∀ a : K, actA g (actA h a) = actA k a) :
    core hφ g * core hφ h = core hφ k := by
  apply Subtype.ext
  exact Prod.ext (one_mul _) (AddEquiv.ext hk)

theorem core_one (hφ : Switched φ) : core hφ (false,false) = 1 := by
  apply Subtype.ext
  exact Prod.ext rfl (AddEquiv.ext fun _ => rfl)

theorem pairList_half (hφ : Switched φ) {l : List (keepers φ)} (hl : Half l) : Half (pairList hφ l) := by
  have c (g h) : core hφ g * core hφ h = core hφ h * core hφ g := by
    apply Subtype.ext
    exact Prod.ext rfl (AddEquiv.ext fun a => nu_comm g h a)
  refine half_append (up φ) _ ?_ (fun y hy a => ?_) l hl
  · refine half_cons (half_cons (l := []) trivial ?_ (fun _ h => absurd h List.not_mem_nil)) ?_ ?_
    · rw [core_mul hφ _ _ (false,false) (by decide),core_one]; exact one_mem _
    · rw [core_mul hφ _ _ (false,false) (by decide),core_one]; exact one_mem _
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      rw [c,mul_inv_cancel_right]; exact Subgroup.subset_closure hy
  · have : ∀ g, Commute (up φ a) (core hφ g) := fun g => by
      apply Subtype.ext
      exact Prod.ext ((mul_one _).trans (one_mul _).symm) ((one_mul _).trans (mul_one _).symm)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl | rfl <;> exact this _

theorem pairList_top (hφ : Plain φ) {l : List (keepers φ)} (hl : cl l = ⊤) : cl (pairList hφ.switched l) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
  obtain ⟨α,h,rfl⟩ := pair_split hφ g
  refine mul_mem ?_ ?_
  · have : cl l ≤ (cl (pairList hφ.switched l)).comap (up φ) := (Subgroup.closure_le _).mpr fun y hy =>
      Subgroup.subset_closure (List.mem_append_left _ (List.mem_map_of_mem hy))
    exact this (hl ▸ Subgroup.mem_top α)
  · have h1 : core hφ.switched (true,false) ∈ cl (pairList hφ.switched l) :=
      Subgroup.subset_closure (List.mem_append_right _ (by simp))
    have h2 : core hφ.switched (false,true) ∈ cl (pairList hφ.switched l) :=
      Subgroup.subset_closure (List.mem_append_right _ (by simp))
    obtain ⟨c,d⟩ := h
    cases c <;> cases d
    · rw [core_one]; exact one_mem _
    · exact h2
    · exact h1
    · rw [← core_mul hφ.switched (true,false) (false,true) (true,true) (by decide)]; exact mul_mem h1 h2

/-- Schalter eines Codes. -/
def mark : List (Bool × Bool) → ℕ → Bool
  | [],_ => false
  | g::gs,n => mark gs (n >>> 1) ^^ (n.testBit 0 && g.2)

theorem mark_word : ∀ (gs : List (Bool × Bool)) (xs : List Q), Flags φ xs gs → gs.length = xs.length →
    (∀ g ∈ gs, g.1 = false) → ∀ n a, φ (PC.word xs n) a = actA (false,mark gs n) a
  | [],[],_,_,_,n,a => by rw [PC.word,map_one]; rfl
  | g::gs,x::xs,h,hl,h0,n,a => by
    have ih := mark_word gs xs (fun i h1 h2 a => h (i+1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) a)
      (Nat.succ.inj hl) (fun g hg => h0 g (List.mem_cons_of_mem _ hg)) (n >>> 1)
    have hx : ∀ a, φ x a = actA g a := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hg : g = (false,g.2) := Prod.ext (h0 g List.mem_cons_self) rfl
    have hc : ∀ (b c : Bool) (a : K), actA (false,b) (actA (false,c) a) = actA (false,b ^^ c) a := by decide
    rw [word_bit,mark,map_mul]
    change φ (PC.word xs (n >>> 1)) (φ _ a) = _
    rw [ih]
    cases n.testBit 0
    · simp
    · simp only [ite_true,Bool.true_and]
      rw [hx,hg,hc]
  | [],_::_,_,h,_,_,_ => by cases h
  | _::_,[],_,h,_,_,_ => by cases h

end Gruppen2048.Fifth
