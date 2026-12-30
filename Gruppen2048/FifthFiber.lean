module

public import Gruppen2048.FifthState
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Int.GCD

/-! Markenstufe: Summe über Bahnen auf einem Bildraum, Stabilisatoren entlang einer Kette mit Primindizes
(2 und 3 kommen vor). Danach bleibt eine 2-Gruppe, auf die der Zustandsabstieg passt. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent

variable {Γ X Y : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y]

/-- Stabilisator von y in H. -/
def stab (H : Subgroup Γ) (y : Y) : Subgroup Γ := H ⊓ MulAction.stabilizer Γ y

theorem mem_stab {H : Subgroup Γ} {y : Y} {g : Γ} : g ∈ stab H y ↔ g ∈ H ∧ g•y = y := Iff.rfl

/-- Eine Bahn: Bahnen auf dem Urbild der Bahn sind Bahnen des Stabilisators auf der Faser. -/
theorem Cnt.fiber {H : Subgroup Γ} (π : X → Y) (hπ : ∀ (g : Γ) x, π (g•x) = g•π x) (y : Y) {n : ℕ}
    (h : Cnt (stab H y) {x | π x = y} n) : Cnt H {x | ∃ g ∈ H, g•y = π x} n := by
  refine Cnt.shrink (S₁ := {x | π x = y}) h (fun x hx => ⟨1,one_mem _,by rw [one_smul]; exact hx.symm⟩) ?_ ?_
  · intro g _ x hx hgx
    have h1 : π x = y := hx
    have h2 : π (g•x) = y := hgx
    rw [hπ,h1] at h2; exact h2
  · rintro x ⟨g,hg,he⟩
    refine ⟨g⁻¹•x,?_,g,hg,smul_inv_smul g x⟩
    change π (g⁻¹•x) = y
    rw [hπ,← he,inv_smul_smul]

/-- Summe über eine Liste von Vertretern, deren Bahnen disjunkt sind und alles überdecken. -/
theorem Cnt.fibers {H : Subgroup Γ} (π : X → Y) (hπ : ∀ (g : Γ) x, π (g•x) = g•π x) :
    ∀ (l : List (Y × ℕ)), l.Pairwise (fun p q => ∀ g ∈ H, g•p.1 ≠ q.1) →
      (∀ p ∈ l, Cnt (stab H p.1) {x | π x = p.1} p.2) →
      Cnt H {x | ∃ p ∈ l, ∃ g ∈ H, g•p.1 = π x} (l.map Prod.snd).sum
  | [],_,_ => ⟨[],rfl,fun _ h => absurd h List.not_mem_nil,.nil,fun _ ⟨_,h,_⟩ => absurd h List.not_mem_nil⟩
  | p::l,hp,hc => by
    rw [List.pairwise_cons] at hp
    rw [List.map_cons,List.sum_cons]
    refine ((hc p List.mem_cons_self).fiber π hπ p.1).union
      (Cnt.fibers π hπ l hp.2 fun q hq => hc q (List.mem_cons_of_mem _ hq)) (fun x => ?_) ?_ ?_
    · constructor
      · rintro ⟨q,hq,h⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact .inl h
        · exact .inr ⟨q,hq,h⟩
      · rintro (h | ⟨q,hq,h⟩)
        · exact ⟨p,List.mem_cons_self,h⟩
        · exact ⟨q,List.mem_cons_of_mem _ hq,h⟩
    · rintro x ⟨g,hg,h1⟩ ⟨q,hq,k,hk,h2⟩
      refine hp.1 q hq (k⁻¹*g) (mul_mem (inv_mem hk) hg) ?_
      rw [mul_smul,h1,← h2,inv_smul_smul]
    · rintro g hg x ⟨k,hk,h⟩
      exact ⟨g*k,mul_mem hg hk,by rw [mul_smul,h,hπ]⟩

/-! ### Kette mit Primindizes -/

/-- Jede Stufe normalisiert die folgende, die p-te Potenz liegt darin. -/
def Prim : List (Γ × ℕ) → Prop
  | [] => True
  | (g,p)::l => Prim l ∧ p.Prime ∧ g^p ∈ cl (l.map Prod.fst) ∧ ∀ k ∈ cl (l.map Prod.fst), g*k*g⁻¹ ∈ cl (l.map Prod.fst) ∧
      g⁻¹*k*g ∈ cl (l.map Prod.fst)

/-- Elemente der größeren Gruppe: Potenz von g mal Element der kleineren. -/
theorem cl_split {g : Γ} {p : ℕ} (hp : 0 < p) {K : Subgroup Γ} (hg : g^p ∈ K) (hn : ∀ k ∈ K, g*k*g⁻¹ ∈ K ∧ g⁻¹*k*g ∈ K)
    {l : List Γ} (hl : cl l = K) {h : Γ} (hh : h ∈ cl (g::l)) : ∃ i < p, ∃ k ∈ K, h = g^i*k := by
  have pull (i : ℕ) : ∀ k ∈ K, ∃ k' ∈ K, k*g^i = g^i*k' := by
    induction i with
    | zero => exact fun k hk => ⟨k,hk,by simp⟩
    | succ i ih =>
      intro k hk
      obtain ⟨k',h1,h2⟩ := ih k hk
      exact ⟨g⁻¹*k'*g,(hn k' h1).2,by rw [pow_succ,← mul_assoc,h2]; group⟩
  have norm (i : ℕ) (k : Γ) (hk : k ∈ K) : ∃ j < p, ∃ k' ∈ K, g^i*k = g^j*k' := by
    refine ⟨i % p,Nat.mod_lt _ hp,(g^p)^(i/p)*k,mul_mem (pow_mem hg _) hk,?_⟩
    rw [← mul_assoc,← pow_mul,← pow_add,Nat.mod_add_div]
  have hmem : g⁻¹ = g^(p-1)*(g^p)⁻¹ := by
    have : g^(p-1)*g = g^p := by rw [← pow_succ,Nat.sub_add_cancel hp]
    rw [← this]; group
  refine Subgroup.closure_induction (p := fun h _ => ∃ i < p, ∃ k ∈ K, h = g^i*k) ?_ ?_ ?_ ?_ hh
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨j,hj,k,hk,h⟩ := norm 1 1 (one_mem _)
      exact ⟨j,hj,k,hk,by rw [← h]; simp⟩
    · exact ⟨0,hp,x,hl ▸ Subgroup.subset_closure hx,by simp⟩
  · exact ⟨0,hp,1,one_mem _,by simp⟩
  · rintro _ _ - - ⟨i,_,k,hk,rfl⟩ ⟨j,_,m,hm,rfl⟩
    obtain ⟨k',h1,h2⟩ := pull j k hk
    obtain ⟨r,hr,n,hn',h⟩ := norm (i+j) (k'*m) (mul_mem h1 hm)
    refine ⟨r,hr,n,hn',?_⟩
    rw [← h,mul_assoc,← mul_assoc k,h2,pow_add]; group
  · rintro _ - ⟨i,_,k,hk,rfl⟩
    have h1 : (g^i)⁻¹ = g^((p-1)*i)*((g^p)⁻¹)^i := by
      have hc : Commute (g^(p-1)) (g^p)⁻¹ := ((Commute.refl g).pow_pow _ _).inv_right
      rw [← inv_pow,hmem,hc.mul_pow,← pow_mul]
    obtain ⟨k',h3,h4⟩ := pull ((p-1)*i) k⁻¹ (inv_mem hk)
    obtain ⟨r,hr,n,hn',h⟩ := norm ((p-1)*i) (k'*((g^p)⁻¹)^i) (mul_mem h3 (pow_mem (inv_mem hg) _))
    refine ⟨r,hr,n,hn',?_⟩
    rw [← h,mul_inv_rev,h1,← mul_assoc,h4,mul_assoc]

section Step

variable {g : Γ} {p : ℕ} {l : List Γ} {s : List Γ} {y : Y}

/-- g führt innerhalb der Bahn: der Stabilisator wächst um k⁻¹g. -/
theorem stab_grow (hp : 0 < p) (hg : g^p ∈ cl l) (hn : ∀ k ∈ cl l, g*k*g⁻¹ ∈ cl l ∧ g⁻¹*k*g ∈ cl l)
    (hs : cl s = stab (cl l) y) {k : Γ} (hk : k ∈ cl l) (hy : k•y = g•y) :
    cl ((k⁻¹*g)::s) = stab (cl (g::l)) y ∧ (k⁻¹*g)^p ∈ cl s ∧
      ∀ t ∈ cl s, (k⁻¹*g)*t*(k⁻¹*g)⁻¹ ∈ cl s ∧ (k⁻¹*g)⁻¹*t*(k⁻¹*g) ∈ cl s := by
  set z := k⁻¹*g with hz
  have hzy : z•y = y := by rw [hz,mul_smul,← hy,inv_smul_smul]
  have hzy' : z⁻¹•y = y := by rw [inv_smul_eq_iff,hzy]
  have hnz : ∀ t ∈ cl l, z*t*z⁻¹ ∈ cl l ∧ z⁻¹*t*z ∈ cl l := by
    intro t ht
    constructor
    · have : z*t*z⁻¹ = k⁻¹*(g*t*g⁻¹)*k := by rw [hz]; group
      rw [this]; exact mul_mem (mul_mem (inv_mem hk) (hn t ht).1) hk
    · have : z⁻¹*t*z = g⁻¹*(k*t*k⁻¹)*g := by rw [hz]; group
      rw [this]; exact (hn _ (mul_mem (mul_mem hk ht) (inv_mem hk))).2
  -- z^i ist g^i bis auf die kleinere Gruppe
  have hpow : ∀ i : ℕ, ∃ t ∈ cl l, z^i = g^i*t := by
    intro i
    induction i with
    | zero => exact ⟨1,one_mem _,by simp⟩
    | succ i ih =>
      obtain ⟨t,ht,h⟩ := ih
      refine ⟨g⁻¹*(t*k⁻¹)*g,(hn _ (mul_mem ht (inv_mem hk))).2,?_⟩
      rw [pow_succ,h,hz,pow_succ]; group
  have hzp : z^p ∈ cl l := by obtain ⟨t,ht,h⟩ := hpow p; rw [h]; exact mul_mem hg ht
  have hfix : ∀ i : ℕ, (z^i)•y = y := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,mul_smul,hzy,ih]
  refine ⟨le_antisymm (cl_le ⟨(cl (g::l)).mul_mem ((cl (g::l)).inv_mem (cl_mono g l hk)) (head_mem g l),hzy⟩ ?_) ?_,?_,?_⟩
  · rw [hs]; exact inf_le_inf_right _ (cl_mono g l)
  · rintro h ⟨h1,h2⟩
    have h2 : h•y = y := h2
    obtain ⟨i,_,t,ht,rfl⟩ := cl_split hp hg hn rfl h1
    obtain ⟨r,hr,h3⟩ := hpow i
    have h4 : g^i*t = z^i*(r⁻¹*t) := by rw [h3]; group
    rw [h4]
    refine mul_mem (pow_mem (head_mem z s) i) (cl_mono z s ?_)
    rw [hs]
    refine ⟨(cl l).mul_mem ((cl l).inv_mem hr) ht,?_⟩
    have : (r⁻¹*t) = (z^i)⁻¹*(g^i*t) := by rw [h4]; group
    change (r⁻¹*t)•y = y
    rw [this,mul_smul,h2,inv_smul_eq_iff,hfix]
  · rw [hs]; exact ⟨hzp,hfix p⟩
  · intro t ht
    rw [hs] at ht ⊢
    have ht2 : t•y = y := ht.2
    refine ⟨⟨(hnz t ht.1).1,?_⟩,(hnz t ht.1).2,?_⟩
    · change (z*t*z⁻¹)•y = y; rw [mul_smul,mul_smul,hzy',ht2,hzy]
    · change (z⁻¹*t*z)•y = y; rw [mul_smul,mul_smul,hzy,ht2,hzy']

/-- g führt aus der Bahn heraus: der Stabilisator bleibt. -/
theorem stab_same (hp : p.Prime) (hg : g^p ∈ cl l) (hn : ∀ k ∈ cl l, g*k*g⁻¹ ∈ cl l ∧ g⁻¹*k*g ∈ cl l)
    (hy : ∀ k ∈ cl l, k•y ≠ g•y) : stab (cl (g::l)) y = stab (cl l) y := by
  refine le_antisymm ?_ (inf_le_inf_right _ (cl_mono g l))
  rintro h ⟨h1,h2⟩
  have h2 : h•y = y := h2
  obtain ⟨i,hi,t,ht,rfl⟩ := cl_split hp.pos hg hn rfl h1
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [pow_zero,one_mul] at h2 ⊢; exact ⟨ht,h2⟩
  · exfalso
    -- Potenzen von g, die y in der Bahn lassen
    let S : ℕ → Prop := fun j => ∃ k ∈ cl l, k•y = (g^j)•y
    have pull (j : ℕ) : ∀ k ∈ cl l, ∃ k' ∈ cl l, g^j*k = k'*g^j := by
      induction j with
      | zero => exact fun k hk => ⟨k,hk,by simp⟩
      | succ j ih =>
        intro k hk
        obtain ⟨k',h1,h2⟩ := ih (g*k*g⁻¹) (hn k hk).1
        exact ⟨k',h1,by rw [pow_succ]; calc g^j*g*k = g^j*(g*k*g⁻¹)*g := by group
                                                _ = _ := by rw [h2,mul_assoc]⟩
    have hadd : ∀ a b, S a → S b → S (a+b) := by
      rintro a b ⟨k,hk,h⟩ ⟨m,hm,h'⟩
      obtain ⟨m',h3,h4⟩ := pull a m hm
      exact ⟨m'*k,mul_mem h3 hk,by
        rw [pow_add,mul_smul (g^a) (g^b) y,← h',← mul_smul (g^a) m y,h4,mul_smul,mul_smul,h]⟩
    have hi' : S i := by
      obtain ⟨t',h3,h4⟩ := pull i t ht
      refine ⟨t'⁻¹,inv_mem h3,?_⟩
      rw [inv_smul_eq_iff,← mul_smul,← h4,h2]
    have hmul : ∀ n, S (i*n) := by
      intro n
      induction n with
      | zero => exact ⟨1,one_mem _,by simp⟩
      | succ n ih => rw [Nat.mul_succ]; exact hadd _ _ ih hi'
    have hcop : Nat.Coprime i p := (Nat.coprime_of_lt_prime hi0.ne' hi hp).symm
    obtain ⟨n,-,hn'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
    obtain ⟨k,hk,h⟩ := hmul n
    have e : g^(i*n) = g*(g^p)^(i*n/p) := by
      conv_lhs => rw [← Nat.mod_add_div (i*n) p,hn',pow_add,pow_one,pow_mul]
    obtain ⟨w,h3,h4⟩ := pull 1 _ (pow_mem hg (i*n/p))
    rw [pow_one] at h4
    rw [e,h4,mul_smul] at h
    exact hy (w⁻¹*k) (mul_mem (inv_mem h3) hk) (by rw [mul_smul,h,inv_smul_smul])

end Step

/-- Sind alle Indizes zwei, passt die Kette zum Abstieg. -/
theorem Prim.half : ∀ l : List (Γ × ℕ), Prim l → (∀ x ∈ l, x.2 = 2) → Half (l.map Prod.fst)
  | [],_,_ => trivial
  | (g,p)::l,⟨h1,_,h3,h4⟩,h2 => by
    have hp : p = 2 := h2 _ List.mem_cons_self
    subst hp
    refine ⟨Prim.half l h1 fun x hx => h2 x (List.mem_cons_of_mem _ hx),fun h hh => ?_⟩
    obtain ⟨i,hi,k,hk,rfl⟩ := cl_split two_pos h3 h4 rfl hh
    interval_cases i
    · left; simpa using hk
    · right; simpa using hk

end Gruppen2048.Fifth.State
