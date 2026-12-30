module

public import Gruppen2048.PcCheck
public import Gruppen2048.PcBound
public import Gruppen2048.PcLayerReady
public import Gruppen2048.FifthAuto

/-! Reihenglieder einer Pc-Gruppe als Endstücke der Erzeugerfolge, auf Codes geprüft. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC
open scoped commutatorElement

variable {Q : Type} [Group Q] {rs : Code} {xs : List Q}

def lastGens (xs : List Q) (k : ℕ) : Subgroup Q := Subgroup.closure {x | x ∈ xs.drop k}

theorem word_split (xs : List Q) (k n : ℕ) (hk : k ≤ xs.length) :
    PC.word xs n = PC.word (xs.drop k) (n >>> k) * PC.word (xs.take k) n := by
  conv_lhs => rw [← List.take_append_drop k xs]
  rw [word_append,List.length_take,min_eq_left hk]

theorem word_in : ∀ (xs : List Q) (H : Subgroup Q), (∀ x ∈ xs, x ∈ H) → ∀ n, PC.word xs n ∈ H
  | [],H,_,n => by rw [PC.word]; exact H.one_mem
  | x::xs,H,h,n => by
    have ih := word_in xs H (fun y hy => h y (List.mem_cons_of_mem _ hy)) (n >>> 1)
    rw [PC.word]; split
    · exact H.mul_mem ih (h x List.mem_cons_self)
    · exact ih

theorem word_low (xs : List Q) : ∀ (n m : ℕ), n % 2^xs.length = m % 2^xs.length → PC.word xs n = PC.word xs m := by
  intro n m h
  rw [← PC.word_mod xs n,← PC.word_mod xs m,h]

/-- Gleicher Rest modulo 2^k: der Quotient liegt im Endstück. -/
theorem last_div (xs : List Q) (k : ℕ) (hk : k ≤ xs.length) {n m : ℕ} (h : n % 2^k = m % 2^k) :
    PC.word xs n * (PC.word xs m)⁻¹ ∈ lastGens xs k := by
  have hl : (xs.take k).length = k := by rw [List.length_take,min_eq_left hk]
  rw [word_split xs k n hk,word_split xs k m hk,word_low (xs.take k) n m (by rw [hl]; exact h)]
  have hin (j : ℕ) : PC.word (xs.drop k) j ∈ lastGens xs k :=
    word_in _ _ (fun x hx => Subgroup.subset_closure hx) j
  have e : ∀ a b c : Q, a * c * (b * c)⁻¹ = a * b⁻¹ := fun a b c => by group
  rw [e]; exact mul_mem (hin _) (inv_mem (hin _))

theorem last_word (xs : List Q) (k : ℕ) (hk : k ≤ xs.length) {n : ℕ} (h : n % 2^k = 0) :
    PC.word xs n ∈ lastGens xs k := by
  have := last_div xs k hk (n := n) (m := 0) (by rw [h,Nat.zero_mod])
  rwa [PC.word_zero,inv_one,mul_one] at this

theorem drop_relations : ∀ (k : ℕ) (rs : Code) (xs : List Q), Relations rs xs → Relations (rs.drop k) (xs.drop k)
  | 0,_,_,h => h
  | k+1,[],[],_ => trivial
  | k+1,_::rs,_::xs,h => drop_relations k rs xs h.1
  | k+1,[],_::_,h => h.elim
  | k+1,_::_,[],h => h.elim

theorem last_code [Finite Q] (hp : PC.Presents rs xs) (k : ℕ) (hk : k ≤ rs.length) {x : Q} (hx : x ∈ lastGens xs k) :
    ∃ m < 2^rs.length, m % 2^k = 0 ∧ PC.word xs m = x := by
  have hl := Relations.length hp.rels
  have hr := drop_relations k rs xs hp.rels
  have h1 : ∃ n, PC.word (xs.drop k) n = x := by
    have hx' : x ∈ Submonoid.closure {x | x ∈ xs.drop k} := by
      rw [← Subgroup.closure_toSubmonoid_of_finite]; exact hx
    refine Submonoid.closure_induction (motive := fun x _ => ∃ n, PC.word (xs.drop k) n = x) ?_ ?_ ?_ hx'
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
      exact ⟨2^i,PC.word_single _ i hi⟩
    · exact ⟨0,PC.word_zero _⟩
    · rintro _ _ - - ⟨n,rfl⟩ ⟨m,rfl⟩
      exact ⟨_,hr.word_mul n m⟩
  obtain ⟨n,hn⟩ := h1
  have hmod : (2^k*n) % 2^rs.length % 2^k = 0 := by
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hk),Nat.mul_mod_right]
  refine ⟨(2^k*n) % 2^rs.length,Nat.mod_lt _ (Nat.two_pow_pos _),hmod,?_⟩
  rw [Relations.word_mod_code hp.rels,word_split xs k _ (by omega)]
  have e1 : (2^k*n) >>> k = n := by rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
  have hlt : (xs.take k).length = k := by rw [List.length_take,min_eq_left (by omega)]
  rw [e1,hn,word_low (xs.take k) (2^k*n) 0 (by rw [hlt,Nat.mul_mod_right,Nat.zero_mod]),PC.word_zero,mul_one]

/-- Alle Codes mit k verschwindenden unteren Bits. -/
def tops (n k : ℕ) : List ℕ := (List.range (2^(n-k))).map (2^k * ·)

theorem mem_tops {n k m : ℕ} (hk : k ≤ n) (hm : m < 2^n) (h : m % 2^k = 0) : m ∈ tops n k := by
  obtain ⟨j,rfl⟩ := Nat.dvd_of_mod_eq_zero h
  refine List.mem_map.mpr ⟨j,List.mem_range.mpr ?_,rfl⟩
  have : 2^n = 2^k * 2^(n-k) := by rw [← pow_add]; congr 1; omega
  rw [this] at hm; exact Nat.lt_of_mul_lt_mul_left hm

theorem last_zero (hp : PC.Presents rs xs) : lastGens xs 0 = ⊤ := by
  refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
  obtain ⟨n,rfl⟩ := hp.exists_word_eq g
  exact last_word xs 0 (Nat.zero_le _) (by simp [Nat.mod_one])

/-- Auf Erzeugern: Stück ab l ist normal, Quadrate und Kommutatoren des Stücks ab k liegen darin. -/
def sinks (rs : Code) (k l : ℕ) : Bool := (List.range rs.length).all fun i =>
  (decide (i < l) || (List.range rs.length).all fun j => PC.mul rs (2^j) (2^i) % 2^l == 2^j % 2^l) &&
  (decide (i < k) || (PC.mul rs (2^i) (2^i) % 2^l == 0 &&
    (List.range rs.length).all fun j => PC.mul rs (2^i) (2^j) % 2^l == PC.mul rs (2^j) (2^i) % 2^l))

theorem normal_of_gens [Finite Q] (N : Subgroup Q) {S T : Set Q} (hT : Subgroup.closure T = ⊤) (hN : N = Subgroup.closure S)
    (h : ∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N) : N.Normal := by
  constructor
  intro n hn g
  have hg : g ∈ Submonoid.closure T := by
    rw [← Subgroup.closure_toSubmonoid_of_finite,hT]; exact Subgroup.mem_top g
  refine Submonoid.closure_induction (motive := fun g _ => ∀ n ∈ N, g * n * g⁻¹ ∈ N) ?_ ?_ ?_ hg n hn
  · intro t ht n hn
    have hle : N ≤ N.comap (MulAut.conj t).toMonoidHom := by
      conv_lhs => rw [hN]
      exact (Subgroup.closure_le _).mpr fun s hs => h t ht s hs
    exact hle hn
  · intro n hn; simpa using hn
  · intro x y _ _ hx hy n hn
    have e : x * y * n * (x*y)⁻¹ = x * (y * n * y⁻¹) * x⁻¹ := by group
    rw [e]; exact hx _ (hy n hn)

/-- Quadrate und Kommutatoren eines Erzeugendensystems genügen modulo einer normalen Untergruppe. -/
theorem sink_gens (N H : Subgroup Q) [N.Normal] {S T : Set Q} (hT : Subgroup.closure T = ⊤) (hH : H = Subgroup.closure S)
    (h2 : ∀ s ∈ S, s * s ∈ N) (hc : ∀ s ∈ S, ∀ t ∈ T, s * t * (t * s)⁻¹ ∈ N) :
    (∀ x ∈ H, x^2 ∈ N) ∧ ∀ x ∈ H, ∀ g, ⁅x,g⁆ ∈ N := by
  let π := QuotientGroup.mk' N
  have one (x : Q) : π x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
  have cen : H ≤ (Subgroup.center (Q ⧸ N)).comap π := by
    rw [hH]
    refine (Subgroup.closure_le _).mpr fun s hs => ?_
    have ht : (⊤ : Subgroup Q) ≤ (Subgroup.centralizer {π s}).comap π := by
      rw [← hT]
      refine (Subgroup.closure_le _).mpr fun t ht => ?_
      change π t ∈ Subgroup.centralizer {π s}
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h := (one _).mpr (hc s hs t ht)
      rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul] at h
      exact h.symm
    change π s ∈ Subgroup.center _
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N g
    exact Subgroup.mem_centralizer_singleton_iff.mp (ht (Subgroup.mem_top g))
  have com (x : Q) (hx : x ∈ H) (g : Q) : π g * π x = π x * π g := Subgroup.mem_center_iff.mp (cen hx) _
  refine ⟨?_,?_⟩
  · intro x hx
    have hx' := hx
    rw [hH] at hx'
    refine Subgroup.closure_induction (p := fun x _ => x^2 ∈ N) ?_ ?_ ?_ ?_ hx'
    · intro s hs; rw [pow_two]; exact h2 s hs
    · rw [one_pow]; exact N.one_mem
    · intro x y hx _ h h'
      rw [← one,map_pow] at *
      have : Commute (π x) (π y) := (com x (hH ▸ hx) y).symm
      rw [map_mul,this.mul_pow,h,h',one_mul]
    · intro x _ h; rw [inv_pow]; exact N.inv_mem h
  · intro x hx g
    rw [← one,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (com x hx g).symm

/-- Jeder Erzeuger ab l ist ein Produkt von Quadraten aus dem Stück ab k. -/
def rises (rs : Code) (k l : ℕ) (ws : List (List ℕ)) : Bool :=
  l + ws.length == rs.length && ws.all (fun w => w.all fun m => m % 2^k == 0) &&
  (List.range ws.length).all fun i =>
    (ws.getD i []).foldl (fun a m => PC.mul rs a (PC.mul rs m m)) 0 == 2^(l+i)

theorem series_step' [Finite Q] (hp : PC.Presents rs xs) {j k l : ℕ} (hk : k ≤ rs.length) (hl : l ≤ rs.length)
    (hj : series Q j = lastGens xs k) (h1 : sinks rs k l = true) (hr : ∀ i, l ≤ i → i < rs.length → PC.word xs (2^i) ∈ series Q (j+1)) :
    series Q (j+1) = lastGens xs l := by
  have hx := Relations.length hp.rels
  have hw (i : ℕ) (hi : i < xs.length) : PC.word xs (2^i) = xs[i] := PC.word_single xs i hi
  simp only [sinks,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.mem_range,beq_iff_eq] at h1
  have hT : Subgroup.closure {x | x ∈ xs} = ⊤ := by
    have := last_zero hp; rwa [lastGens,List.drop_zero] at this
  have hN : (lastGens xs l).Normal := by
    refine normal_of_gens (lastGens xs l) hT rfl ?_
    intro t ht s hs
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ht
    obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp hs
    have h := last_div xs l (by omega) ((h1 (l+i) (by omega)).1.resolve_left (by omega) j (by omega))
    rwa [hp.rels.word_mul,hw _ hj,hw _ (by omega)] at h
  obtain ⟨g1,g2⟩ := sink_gens (lastGens xs l) (lastGens xs k) hT rfl (by
      intro s hs
      obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp hs
      have h := last_word xs l (by omega) ((h1 (k+i) (by omega)).2.resolve_left (by omega)).1
      rwa [hp.rels.word_mul,hw _ (by omega)] at h) (by
      intro s hs t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp hs
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ht
      have h := last_div xs l (by omega) (((h1 (k+i) (by omega)).2.resolve_left (by omega)).2 j (by omega))
      rwa [hp.rels.word_mul,hp.rels.word_mul,hw _ (by omega),hw _ hj] at h)
  apply le_antisymm
  · rw [series_succ,hj]
    refine sup_le ((Subgroup.closure_le _).mpr ?_) (Subgroup.commutator_le.mpr fun x hx' g _ => g2 x hx' g)
    rintro _ ⟨x,hx',rfl⟩; exact g1 x hx'
  · refine (Subgroup.closure_le _).mpr fun x hx' => ?_
    obtain ⟨i,hi,rfl⟩ := List.mem_drop_iff_getElem.mp hx'
    have := hr (l+i) (by omega) (by omega)
    rwa [hw _ (by omega)] at this

/-- Fassung mit Quadratwörtern. -/
theorem series_step [Finite Q] (hp : PC.Presents rs xs) {j k l : ℕ} (hk : k ≤ rs.length) (hl : l ≤ rs.length)
    (hj : series Q j = lastGens xs k) (h1 : sinks rs k l = true) (ws : List (List ℕ)) (h2 : rises rs k l ws = true) :
    series Q (j+1) = lastGens xs l := by
  have hx := Relations.length hp.rels
  refine series_step' hp hk hl hj h1 fun i' hi1 hi2 => ?_
  · simp only [rises,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq] at h2
    obtain ⟨⟨h2,h3⟩,h4⟩ := h2
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi1
    have hi' : i < ws.length := by omega
    have h5 := h4 i hi'
    have hw : ∀ (w : List ℕ), (∀ m ∈ w, m % 2^k = 0) → ∀ a, PC.word xs a ∈ series Q (j+1) →
        PC.word xs (w.foldl (fun a m => PC.mul rs a (PC.mul rs m m)) a) ∈ series Q (j+1) := by
      intro w
      induction w with
      | nil => intro _ a ha; exact ha
      | cons m w ih =>
        intro hw a ha
        refine ih (fun m hm => hw m (List.mem_cons_of_mem _ hm)) _ ?_
        rw [hp.rels.word_mul,hp.rels.word_mul,← pow_two]
        refine mul_mem ha ?_
        have : PC.word xs m ∈ series Q j := hj ▸ last_word xs k (by omega) (hw m List.mem_cons_self)
        exact (series_succ (G := Q) j).ge (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨_,this,rfl⟩))
    have h6 := hw (ws.getD i []) (h3 _ (by simp [List.getD_eq_getElem?_getD,hi'])) 0
      (by rw [PC.word_zero]; exact one_mem _)
    rwa [h5] at h6

theorem last_end (hp : PC.Presents rs xs) : lastGens xs rs.length = ⊥ := by
  rw [lastGens,← Relations.length hp.rels,List.drop_length]; simp

end Gruppen2048.Fifth
