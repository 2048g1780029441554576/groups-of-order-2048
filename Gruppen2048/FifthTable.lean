module

public import Gruppen2048.FifthStep

/-! Tabelle gleicher Zustände, schichtweise geprüft. Jede Abbildung ist eine Zahl. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth.State

open Descent

def encV (n : ℕ) (u : Vec) : ℕ := u.1 ||| (u.2 <<< n)
def decV (n : ℕ) (m : ℕ) : Vec := (m % 2^n,m >>> n)
def encR (n w : ℕ) : List Vec → ℕ
  | [] => 0
  | r::rs => encV n r ||| (encR n w rs <<< w)
def decR (n w : ℕ) : ℕ → ℕ → List Vec
  | 0,_ => []
  | k+1,m => decV n (m % 2^w) :: decR n w k (m >>> w)
def enc (n w : ℕ) (e : Elt) : ℕ := encR n w (e.2::e.1)
def dec (n w : ℕ) (m : ℕ) : Elt := (decR n w n (m >>> w),decV n (m % 2^w))

def Fine (n a : ℕ) (u : Vec) : Prop := u.1 < 2^n ∧ u.2 < 2^a

theorem encV_lt {n a : ℕ} {u : Vec} (h : Fine n a u) : encV n u < 2^(n+a) := by
  refine Nat.or_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))) ?_
  rw [Nat.shiftLeft_eq,pow_add,mul_comm]; exact Nat.mul_lt_mul_of_pos_left h.2 (Nat.two_pow_pos n)

theorem low_or {n x y : ℕ} (h : x < 2^n) : (x ||| (y <<< n)) % 2^n = x ∧ (x ||| (y <<< n)) >>> n = y := by
  constructor
  · refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases hi : i < n
    · simp [hi,not_le.mpr hi]
    · simp [hi,Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hi)))]
  · refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right n i)))]
    simp

theorem decV_enc {n a : ℕ} {u : Vec} (h : Fine n a u) : decV n (encV n u) = u :=
  Prod.ext (low_or h.1).1 (low_or h.1).2

theorem decR_enc {n a : ℕ} : ∀ rs : List Vec, (∀ r ∈ rs, Fine n a r) → decR n (n+a) rs.length (encR n (n+a) rs) = rs
  | [],_ => rfl
  | r::rs,h => by
    have hr := h r List.mem_cons_self
    obtain ⟨h1,h2⟩ := low_or (y := encR n (n+a) rs) (encV_lt hr)
    rw [List.length_cons,decR,encR,h1,h2,decV_enc hr,decR_enc rs fun r hr => h r (List.mem_cons_of_mem _ hr)]

theorem dec_enc {n a : ℕ} {e : Elt} (hl : e.1.length = n) (hr : ∀ r ∈ e.1, Fine n a r) (hv : Fine n a e.2) :
    dec n (n+a) (enc n (n+a) e) = e := by
  obtain ⟨h1,h2⟩ := low_or (y := encR n (n+a) e.1) (encV_lt hv)
  rw [dec,enc,encR,h1,h2,decV_enc hv]
  conv_lhs => rw [← hl]
  exact Prod.ext (by rw [hl]; conv_lhs => rw [← hl]
                     rw [hl]; have := decR_enc e.1 hr; rwa [hl] at this) rfl

theorem down_fine (N a : ℕ) (u : Vec) : Fine (nextN N a) (nextA a) (down N a u) := by
  cases a with
  | zero => exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _),Nat.two_pow_pos _⟩
  | succ A =>
    refine ⟨?_,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    refine Nat.xor_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N))) ?_
    change (bif u.2.testBit 0 then 2^N else 0) < 2^(N+1)
    cases u.2.testBit 0
    · exact Nat.two_pow_pos _
    · exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N)

theorem kid_dec {N a : ℕ} {e : Elt} (h : e.1.length = N+1) :
    dec (nextN N a) (nextN N a + nextA a) (enc (nextN N a) (nextN N a + nextA a) (kid N a e)) = kid N a e := by
  refine dec_enc ?_ ?_ (down_fine _ _ _)
  · cases a <;> simp [kid,nextN,h]
  · intro r hr
    cases a with
    | zero => obtain ⟨u,-,rfl⟩ := List.mem_map.mp hr; exact down_fine _ _ _
    | succ A =>
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨u,-,rfl⟩ := List.mem_map.mp hr; exact down_fine _ _ _
      · rw [List.mem_singleton.mp hr]; exact down_fine _ _ _

/-- Zeile: gepackte Abbildungen, Bahnenzahl, Verweise auf die Kinder. -/
abbrev Line := List ℕ × ℕ × ℕ × ℕ

def same : List ℕ → List ℕ → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && same xs ys
  | _,_ => false

theorem same_eq : ∀ {x y : List ℕ}, same x y = true → x = y
  | [],[],_ => rfl
  | [],_::_,h => absurd h Bool.false_ne_true
  | _::_,[],h => absurd h Bool.false_ne_true
  | x::xs,y::ys,h => by
    rw [same,Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1,same_eq h.2]

/-- Bahnenzahl eines Kindes. -/
def look (n a : ℕ) (prev : List Line) (es : List Elt) (p : ℕ) : Option ℕ := match es with
  | [] => some (2^(n+a))
  | _::_ => match prev[p]? with
    | none => none
    | some l => bif same (es.map (enc n (n+a))) l.1 then some l.2.1 else none

def lineOk (N a : ℕ) (prev : List Line) (l : Line) : Bool :=
  let es := l.1.map (dec (N+1) (N+1+a))
  es.all (topOk N) && match pivot es with
  | (some _,es') => match look (nextN N a) (nextA a) prev (kidsA N a es') l.2.2.1 with
    | some c => Nat.beq c l.2.1
    | none => false
  | (none,es') => match look (nextN N a) (nextA a) prev (kidsA N a es') l.2.2.1,look (nextN N a) (nextA a) prev (kidsB N a es') l.2.2.2 with
    | some c,some d => Nat.beq (c+d) l.2.1
    | _,_ => false

def Good (n a : ℕ) (ls : List Line) : Prop := ∀ l ∈ ls, St n a (l.1.map (dec n (n+a))) l.2.1

theorem Good.nil (n a : ℕ) : Good n a [] := fun _ h => absurd h List.not_mem_nil

theorem look_sound {n a : ℕ} {prev : List Line} (hp : Good n a prev) {es : List Elt} {p c : ℕ}
    (hd : ∀ e ∈ es, dec n (n+a) (enc n (n+a) e) = e) (h : look n a prev es p = some c) : St n a es c := by
  unfold look at h
  split at h
  · cases h; exact St.done n a
  · split at h
    · cases h
    · rename_i es' _ _ l hl
      cases hs : same ((_::_ : List Elt).map (enc n (n+a))) l.1
      · rw [hs] at h; cases h
      · rw [hs] at h
        cases h
        have := hp l (List.mem_of_getElem? hl)
        rw [← same_eq hs,List.map_map] at this
        have e : ∀ L : List Elt, (∀ e ∈ L, dec n (n+a) (enc n (n+a) e) = e) → L.map (dec n (n+a) ∘ enc n (n+a)) = L :=
          fun L h => (List.map_congr_left h).trans (List.map_id L)
        rwa [e _ hd] at this

theorem red_mem {s : Elt → Bool} {P : Elt → Prop} (hc : ∀ e x, P e → P x → P (Descent.comp e x)) : ∀ es : List Elt, (∀ e ∈ es, P e) →
    (∀ e ∈ (red s Descent.comp es).2, P e) ∧ ∀ x, (red s Descent.comp es).1 = some x → P x
  | [],_ => ⟨fun _ h => absurd h List.not_mem_nil,fun _ h => by cases h⟩
  | e::es,h => by
    obtain ⟨h1,h2⟩ := red_mem hc es fun e he => h e (List.mem_cons_of_mem _ he)
    have h0 := h e List.mem_cons_self
    rw [red]
    rcases hq : red s Descent.comp es with ⟨_ | x,l⟩
    · rw [hq] at h1
      cases s e
      · refine ⟨fun y hy => ?_,fun _ h => by cases h⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h0
        · exact h1 y hy
      · exact ⟨h1,fun x hx => by cases hx; exact h0⟩
    · rw [hq] at h1 h2
      have hx := h2 x rfl
      refine ⟨fun y hy => ?_,fun y hy => by cases hy; exact hx⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · cases s e
        · exact h0
        · exact hc _ _ h0 hx
      · exact h1 y hy

theorem lineOk_sound {N a : ℕ} {prev : List Line} (hp : Good (nextN N a) (nextA a) prev) {l : Line}
    (h : lineOk N a prev l = true) : St (N+1) a (l.1.map (dec (N+1) (N+1+a))) l.2.1 := by
  rw [lineOk,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have hl := (red_mem (s := fun e : Elt => e.2.1.testBit 0) (P := fun e => topOk N e = true) (fun e x => topOk_comp) _
    (List.all_eq_true.mp h1)).1
  have len {e : Elt} (he : topOk N e = true) : e.1.length = N+1 := by
    obtain ⟨r,rs,e1,-,e3,-⟩ := topOk_spec he; rw [e1,List.length_cons,e3]
  have hs := step (N := N) (a := a) h1
  rw [pivot] at h2 hs
  have hA {es' : List Elt} (he : ∀ e ∈ es', topOk N e = true) : ∀ e ∈ kidsA N a es',
      dec (nextN N a) (nextN N a + nextA a) (enc (nextN N a) (nextN N a + nextA a) e) = e := by
    intro e hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hm)
    exact kid_dec (len (he x hx))
  have hB {es' : List Elt} (he : ∀ e ∈ es', topOk N e = true) : ∀ e ∈ kidsB N a es',
      dec (nextN N a) (nextN N a + nextA a) (enc (nextN N a) (nextN N a + nextA a) e) = e := by
    intro e hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter hm)
    exact kid_dec (len (he x hx) : (adv (1,0) x).1.length = N+1)
  rcases hq : red (fun e : Elt => e.2.1.testBit 0) Descent.comp (l.1.map (dec (N+1) (N+1+a))) with ⟨_ | x,es'⟩
  · rw [hq] at h2 hs hl
    dsimp only at h2 hs hl
    split at h2
    · rename_i c d hc hd
      rw [← Nat.eq_of_beq_eq_true h2]
      exact hs c d (look_sound hp (hA hl) hc) (look_sound hp (hB hl) hd)
    · cases h2
  · rw [hq] at h2 hs hl
    dsimp only at h2 hs hl
    split at h2
    · rename_i c hc
      rw [← Nat.eq_of_beq_eq_true h2]
      exact hs c (look_sound hp (hA hl) hc)
    · cases h2

theorem Good.append {n a : ℕ} {l m : List Line} (h : Good n a l) (h' : Good n a m) : Good n a (l ++ m) :=
  fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)

theorem Good.next {N a : ℕ} {prev ls : List Line} (hp : Good (nextN N a) (nextA a) prev)
    (h : ls.all (lineOk N a prev) = true) : Good (N+1) a ls :=
  fun _ hl => lineOk_sound hp (List.all_eq_true.mp h _ hl)

end Gruppen2048.Fifth.State
