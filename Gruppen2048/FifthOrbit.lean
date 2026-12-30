module

public import Gruppen2048.FifthFiber

/-! Bahn und Stabilisator einer Marke entlang einer Kette mit Primindizes, durch Rechnen mit Vertretern der Gruppenelemente.
Dazu: Ketten lassen sich entlang eines Homomorphismus mit bekanntem Kern anheben. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent

/-- Rechnen mit Vertretern: E steht für Gruppenelemente, n für Marken. -/
structure Calc (E Γ Y : Type) [Group Γ] [MulAction Γ Y] where
  mul : E → E → E
  act : E → ℕ → ℕ
  rep : E → Γ → Prop
  lab : ℕ → Y
  dom : ℕ → Prop
  inj : ∀ m n, dom m → dom n → lab m = lab n → m = n
  rep_mul : ∀ {e e' g g'}, rep e g → rep e' g' → rep (mul e e') (g*g')
  rep_act : ∀ {e g}, rep e g → ∀ n, dom n → dom (act e n) ∧ g • lab n = lab (act e n)

variable {E Γ Y : Type} [Group Γ] [MulAction Γ Y] (C : Calc E Γ Y)

/-- Wort in der Kette, angewandt vor e. -/
def wordE (mul : E → E → E) (l : List E) : List ℕ → E → E
  | [],e => e
  | i::w,e => match l[i]? with
    | some x => mul x (wordE mul l w e)
    | none => wordE mul l w e

def powers (act : E → ℕ → ℕ) (e : E) : ℕ → List ℕ → List ℕ
  | 0,_ => []
  | p+1,O => O ++ powers act e p (O.map (act e))

def has (O : List ℕ) (n : ℕ) : Bool := O.any (Nat.beq n)

theorem has_iff {O : List ℕ} {n : ℕ} : has O n = true ↔ n ∈ O := by
  simp [has]

/-- Lauf entlang der Kette: Bahn und Stabilisator; `some w`: Bahn bleibt, w korrigiert; `none`: Bahn wächst. -/
def run (mul : E → E → E) (act : E → ℕ → ℕ) (y : ℕ) : List (E × ℕ) → List (Option (List ℕ)) → Option (List ℕ × List (E × ℕ))
  | [],_ => some ([y],[])
  | _::_,[] => none
  | (e,p)::l,c::cs => match run mul act y l cs with
    | none => none
    | some (O,s) => match c with
      | some w => let z := wordE mul (l.map Prod.fst) w e; bif Nat.beq (act z y) y then some (O,(z,p)::s) else none
      | none => bif has O (act e y) then none else some (powers act e p O,s)

/-- Elemente zur Kette. -/
def Reps (es : List (E × ℕ)) (gs : List (Γ × ℕ)) : Prop := List.Forall₂ (fun e g => C.rep e.1 g.1 ∧ e.2 = g.2) es gs

theorem wordE_rep {es : List (E × ℕ)} {gs : List (Γ × ℕ)} (h : Reps C es gs) {e : E} {g : Γ} (hg : C.rep e g) :
    ∀ w : List ℕ, ∃ k ∈ cl (gs.map Prod.fst), C.rep (wordE C.mul (es.map Prod.fst) w e) (k*g)
  | [] => ⟨1,one_mem _,by rw [one_mul]; exact hg⟩
  | i::w => by
    obtain ⟨k,hk,h1⟩ := wordE_rep h hg w
    rw [wordE]
    have hl := h.length_eq
    by_cases hi : i < es.length
    · have h2 := List.Forall₂.get h hi (hl ▸ hi)
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      refine ⟨(gs[i]'(hl ▸ hi)).1*k,mul_mem (Subgroup.subset_closure ?_) hk,?_⟩
      · exact List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩
      · rw [mul_assoc]; simpa using C.rep_mul h2.1 h1
    · rw [List.getElem?_eq_none (by simpa using hi)]
      exact ⟨k,hk,h1⟩

theorem pow_pull {g : Γ} {K : Subgroup Γ} (hn : ∀ k ∈ K, g*k*g⁻¹ ∈ K ∧ g⁻¹*k*g ∈ K) (i : ℕ) : ∀ k ∈ K, ∃ k' ∈ K, g^i*k = k'*g^i := by
  induction i with
  | zero => exact fun k hk => ⟨k,hk,by simp⟩
  | succ i ih =>
    intro k hk
    obtain ⟨k',h1,h2⟩ := ih k hk
    exact ⟨g*k'*g⁻¹,(hn k' h1).1,by rw [pow_succ',mul_assoc,h2]; group⟩

theorem powers_mem {e : E} {g : Γ} (hg : C.rep e g) : ∀ (p : ℕ) (O : List ℕ), (∀ n ∈ O, C.dom n) →
    (∀ n ∈ powers C.act e p O, C.dom n) ∧ ∀ y, (∃ n ∈ powers C.act e p O, C.lab n = y) ↔ ∃ i < p, ∃ n ∈ O, y = g^i • C.lab n
  | 0,O,_ => ⟨fun _ h => absurd h List.not_mem_nil,fun y => ⟨fun ⟨_,h,_⟩ => absurd h List.not_mem_nil,fun ⟨_,h,_⟩ => absurd h (Nat.not_lt_zero _)⟩⟩
  | p+1,O,hO => by
    have hO' : ∀ n ∈ O.map (C.act e), C.dom n := by
      intro n hn; obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hn; exact (C.rep_act hg m (hO m hm)).1
    obtain ⟨h1,h2⟩ := powers_mem hg p (O.map (C.act e)) hO'
    refine ⟨fun n hn => ?_,fun y => ⟨?_,?_⟩⟩
    · rcases List.mem_append.mp hn with h | h
      · exact hO n h
      · exact h1 n h
    · rintro ⟨n,hn,rfl⟩
      rcases List.mem_append.mp hn with h | h
      · exact ⟨0,Nat.succ_pos _,n,h,by simp⟩
      · obtain ⟨i,hi,m,hm,h3⟩ := (h2 _).mp ⟨n,h,rfl⟩
        obtain ⟨m,hm',rfl⟩ := List.mem_map.mp hm
        exact ⟨i+1,Nat.succ_lt_succ hi,m,hm',by rw [h3,← (C.rep_act hg m (hO m hm')).2,← mul_smul,pow_succ]⟩
    · rintro ⟨i,hi,n,hn,rfl⟩
      cases i with
      | zero => exact ⟨n,List.mem_append_left _ hn,by simp⟩
      | succ i =>
        obtain ⟨m,hm,h3⟩ := (h2 (g^i • C.lab (C.act e n))).mpr ⟨i,Nat.lt_of_succ_lt_succ hi,_,List.mem_map.mpr ⟨n,hn,rfl⟩,rfl⟩
        exact ⟨m,List.mem_append_right _ hm,by rw [h3,← (C.rep_act hg n (hO n hn)).2,← mul_smul,pow_succ]⟩

/-- Ergebnis eines Laufs. -/
theorem run_sound (y : ℕ) (hy : C.dom y) : ∀ (es : List (E × ℕ)) (gs : List (Γ × ℕ)) (cs : List (Option (List ℕ))) (O : List ℕ) (s : List (E × ℕ)),
    Reps C es gs → Prim gs → run C.mul C.act y es cs = some (O,s) →
    ∃ ts, Reps C s ts ∧ Prim ts ∧ cl (ts.map Prod.fst) = stab (cl (gs.map Prod.fst)) (C.lab y) ∧ (∀ n ∈ O, C.dom n) ∧
      ∀ z, (∃ n ∈ O, C.lab n = z) ↔ ∃ g ∈ cl (gs.map Prod.fst), g • C.lab y = z
  | [],gs,cs,O,s,hr,_,h => by
    cases hr
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    have hb : cl (([] : List (Γ × ℕ)).map Prod.fst) = ⊥ := by simp [cl]
    refine ⟨[],.nil,trivial,?_,by simpa using hy,fun z => ?_⟩
    · rw [hb]; symm; exact bot_unique fun x hx => hx.1
    · rw [hb]
      constructor
      · rintro ⟨n,hn,rfl⟩; exact ⟨1,one_mem _,by rw [one_smul,List.mem_singleton.mp hn]⟩
      · rintro ⟨g,hg,rfl⟩; exact ⟨y,List.mem_singleton_self y,by rw [Subgroup.mem_bot.mp hg,one_smul]⟩
  | _::_,_,[],_,_,_,_,h => by simp [run] at h
  | (e,p)::es,gs,c::cs,O,s,hr,hp,h => by
    cases hr with
    | @cons _ g _ gs hg hr =>
    obtain ⟨g,q⟩ := g
    obtain ⟨hg,rfl⟩ := hg
    obtain ⟨hp1,hp2,hp3,hp4⟩ := hp
    rw [run] at h
    cases hq : run C.mul C.act y es cs with
    | none => rw [hq] at h; cases h
    | some Os =>
      obtain ⟨O₀,s₀⟩ := Os
      obtain ⟨ts,h1,h2,h3,h4,h5⟩ := run_sound y hy es gs cs O₀ s₀ hr hp1 hq
      rw [hq] at h
      dsimp only at h hg
      rw [List.map_cons]
      cases c with
      | some w =>
        dsimp only at h
        obtain ⟨k,hk,hz⟩ := wordE_rep C hr hg w
        cases hb : Nat.beq (C.act (wordE C.mul (es.map Prod.fst) w e) y) y with
        | false => rw [hb] at h; cases h
        | true =>
          rw [hb] at h
          simp only [cond_true,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          have e1 := (C.rep_act hz y hy).2
          rw [Nat.eq_of_beq_eq_true hb] at e1
          have hky : k⁻¹ • C.lab y = g • C.lab y := by rw [inv_smul_eq_iff,← mul_smul,e1]
          obtain ⟨g1,g2,g3⟩ := stab_grow hp2.pos hp3 hp4 h3 (inv_mem hk) hky
          rw [inv_inv] at g1 g2 g3
          refine ⟨(k*g,p)::ts,.cons ⟨hz,rfl⟩ h1,⟨h2,hp2,g2,g3⟩,g1,h4,fun z => (h5 z).trans ⟨?_,?_⟩⟩
          · rintro ⟨x,hx,h⟩; exact ⟨x,cl_mono g _ hx,h⟩
          · rintro ⟨x,hx,rfl⟩
            obtain ⟨i,-,t,ht,rfl⟩ := cl_split hp2.pos hp3 hp4 rfl hx
            -- g^i t y liegt in der alten Bahn
            have hpow : ∀ i, ∃ k ∈ cl (gs.map Prod.fst), k • C.lab y = g^i • C.lab y := by
              intro i
              induction i with
              | zero => exact ⟨1,one_mem _,by simp⟩
              | succ i ih =>
                obtain ⟨m,hm,h6⟩ := ih
                refine ⟨g*m*g⁻¹*k⁻¹,mul_mem (hp4 m hm).1 (inv_mem hk),?_⟩
                rw [mul_smul,hky,pow_succ',mul_smul g,← h6,← mul_smul,← mul_smul]; congr 1; group
            obtain ⟨t',ht',h7⟩ := pow_pull hp4 i t ht
            obtain ⟨m,hm,h6⟩ := hpow i
            exact ⟨t'*m,mul_mem ht' hm,by rw [h7,mul_smul,mul_smul,h6]⟩
      | none =>
        dsimp only at h
        cases hb : has O₀ (C.act e y) with
        | true => rw [hb] at h; cases h
        | false =>
          rw [hb] at h
          simp only [cond_false,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          have hne : ∀ k ∈ cl (gs.map Prod.fst), k • C.lab y ≠ g • C.lab y := by
            intro k hk he
            obtain ⟨n,hn,h6⟩ := (h5 _).mpr ⟨k,hk,he⟩
            obtain ⟨d,h7⟩ := C.rep_act hg y hy
            rw [h7] at h6
            have := C.inj _ _ (h4 n hn) d h6
            rw [← Bool.not_eq_true,has_iff] at hb
            exact hb (this ▸ hn)
          obtain ⟨p1,p2⟩ := powers_mem C hg p O₀ h4
          refine ⟨ts,h1,h2,h3.trans (stab_same hp2 hp3 hp4 hne).symm,p1,fun z => (p2 z).trans ⟨?_,?_⟩⟩
          · rintro ⟨i,_,n,hn,rfl⟩
            obtain ⟨k,hk,h6⟩ := (h5 _).mp ⟨n,hn,rfl⟩
            exact ⟨g^i*k,mul_mem (pow_mem (head_mem g _) i) (cl_mono g _ hk),by rw [mul_smul,h6]⟩
          · rintro ⟨x,hx,rfl⟩
            obtain ⟨i,hi,t,ht,rfl⟩ := cl_split hp2.pos hp3 hp4 rfl hx
            obtain ⟨n,hn,h6⟩ := (h5 _).mpr ⟨t,ht,rfl⟩
            exact ⟨i,hi,n,hn,by rw [mul_smul,h6]⟩

/-! ### Anheben einer Kette -/

/-- π bildet ab; der Kern (innerhalb der erzeugten Gruppe) wird vom hinteren Kettenstück erzeugt. -/
theorem Prim.lift {Δ : Type} [Group Δ] (π : Γ →* Δ) (ks : List (Γ × ℕ)) (hk : Prim ks) (hker : cl (ks.map Prod.fst) = π.ker) :
    ∀ (ls : List (Γ × ℕ)), Prim (ls.map fun x => (π x.1,x.2)) → Prim (ls ++ ks) ∧
      ∀ g, g ∈ cl ((ls ++ ks).map Prod.fst) ↔ π g ∈ cl ((ls.map fun x => (π x.1,x.2)).map Prod.fst)
  | [],_ => ⟨hk,fun g => by
      rw [List.nil_append,hker,MonoidHom.mem_ker]; simp [cl]⟩
  | (g,p)::ls,⟨h1,h2,h3,h4⟩ => by
    obtain ⟨a1,a2⟩ := Prim.lift π ks hk hker ls h1
    dsimp only at h2 h3 h4
    refine ⟨⟨a1,h2,(a2 _).mpr (by rw [map_pow]; exact h3),fun k hk => ?_⟩,fun x => ?_⟩
    · obtain ⟨b1,b2⟩ := h4 _ ((a2 k).mp hk)
      exact ⟨(a2 _).mpr (by rw [map_mul,map_mul,map_inv]; exact b1),(a2 _).mpr (by rw [map_mul,map_mul,map_inv]; exact b2)⟩
    · rw [List.cons_append,List.map_cons,List.map_cons,List.map_cons]
      constructor
      · intro hx
        refine Subgroup.closure_induction (p := fun x _ => π x ∈ _) ?_ ?_ ?_ ?_ hx
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact head_mem _ _
          · exact cl_mono _ _ ((a2 y).mp (Subgroup.subset_closure hy))
        · rw [map_one]; exact one_mem _
        · rintro a b - - ha hb; rw [map_mul]; exact mul_mem ha hb
        · rintro a - ha; rw [map_inv]; exact inv_mem ha
      · intro hx
        obtain ⟨i,_,t,ht,h⟩ := cl_split h2.pos h3 h4 rfl hx
        have h5 : (g^i)⁻¹*x ∈ cl ((ls++ks).map Prod.fst) := (a2 _).mpr (by
          rw [map_mul,map_inv,map_pow,h,inv_mul_cancel_left]; exact ht)
        have : x = g^i*((g^i)⁻¹*x) := by group
        rw [this]
        exact mul_mem (pow_mem (head_mem g _) i) (cl_mono g _ h5)

end Gruppen2048.Fifth.State
