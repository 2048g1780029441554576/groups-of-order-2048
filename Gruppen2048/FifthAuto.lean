module

public import Gruppen2048.FifthPc
public import Gruppen2048.PcCheck
public import Gruppen2048.PcBound

/-! Vollständigkeit einer Liste von Automorphismen über eine Basisbildkette.
Stufe k: jedes mögliche Bild von x_k (bei festen x_0..x_{k-1}) kommt entweder durch ein
gelistetes Produkt zustande oder wird durch eine kurze Wortgleichung widerlegt. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open PC

variable {Q : Type} [Group Q] {rs : Code} {xs : List Q}

/-- Produkt der Buchstaben w an den Codes e. -/
def wcode (rs : Code) (e : List ℕ) (w : List ℕ) : ℕ :=
  w.foldl (fun a i => PC.mul rs a (e.getD i 0)) 0

theorem wcode_word (hp : PC.Presents rs xs) (e w : List ℕ) :
    PC.word xs (wcode rs e w) = (w.map fun i => PC.word xs (e.getD i 0)).prod := by
  have key : ∀ (w : List ℕ) (a : ℕ),
      PC.word xs (w.foldl (fun a i => PC.mul rs a (e.getD i 0)) a) =
        PC.word xs a * (w.map fun i => PC.word xs (e.getD i 0)).prod := by
    intro w
    induction w with
    | nil => intro a; simp
    | cons i w ih =>
      intro a
      rw [List.foldl_cons,ih,Relations.word_mul hp.rels,List.map_cons,List.prod_cons,mul_assoc]
  rw [wcode,key,PC.word_zero,one_mul]

theorem wcode_lt (hb : Bounded rs) (e : List ℕ) (he : ∀ x ∈ e, x < 2^rs.length) (w : List ℕ) :
    wcode rs e w < 2^rs.length := by
  have h0 (i : ℕ) : e.getD i 0 < 2^rs.length := by
    rw [List.getD_eq_getElem?_getD]
    cases h : e[i]? with
    | none => exact Nat.two_pow_pos _
    | some x => exact he x (List.mem_of_getElem? h)
  have key : ∀ (w : List ℕ) (a : ℕ), a < 2^rs.length →
      w.foldl (fun a i => PC.mul rs a (e.getD i 0)) a < 2^rs.length := by
    intro w
    induction w with
    | nil => intro a ha; exact ha
    | cons i w ih => intro a ha; exact ih _ (hb.mul_lt ha (h0 i))
  exact key w 0 (Nat.two_pow_pos _)

/-- Die ersten k Erzeuger, dahinter n. -/
def pre (k n : ℕ) : List ℕ := (List.range k).map (2^·) ++ [n]

/-- Die Gleichung w₁ = w₂ gilt an e genau dann, wenn sie an den Erzeugern gilt. -/
def agree (rs : Code) (e e' : List ℕ) (t : List ℕ × List ℕ) : Bool :=
  (wcode rs e t.1 == wcode rs e t.2) == (wcode rs e' t.1 == wcode rs e' t.2)

theorem agree_of_auto (hb : Bounded rs) (hp : PC.Presents rs xs) (α : Q ≃* Q) (e e' : List ℕ)
    (he : ∀ x ∈ e, x < 2^rs.length) (he' : ∀ x ∈ e', x < 2^rs.length)
    (h : ∀ i, PC.word xs (e'.getD i 0) = α (PC.word xs (e.getD i 0))) (t : List ℕ × List ℕ) :
    agree rs e e' t = true := by
  have hw (w : List ℕ) : PC.word xs (wcode rs e' w) = α (PC.word xs (wcode rs e w)) := by
    rw [wcode_word hp,wcode_word hp,map_list_prod,List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => h i
  have iff' (d : List ℕ) (hd : ∀ x ∈ d, x < 2^rs.length) :
      wcode rs d t.1 = wcode rs d t.2 ↔ PC.word xs (wcode rs d t.1) = PC.word xs (wcode rs d t.2) :=
    ⟨fun h => by rw [h],fun h => hp.unique (wcode_lt hb d hd _) (wcode_lt hb d hd _) h⟩
  have : wcode rs e t.1 = wcode rs e t.2 ↔ wcode rs e' t.1 = wcode rs e' t.2 := by
    rw [iff' e he,iff' e' he',hw,hw,α.apply_eq_iff_eq]
  simp only [agree,beq_iff_eq]
  by_cases h1 : wcode rs e t.1 = wcode rs e t.2
  · rw [beq_iff_eq.mpr h1,beq_iff_eq.mpr (this.mp h1)]
  · rw [beq_eq_false_iff_ne.mpr h1,beq_eq_false_iff_ne.mpr (mt this.mpr h1)]

/-- Automorphismus zu einer Bilderliste mit Umkehrliste. -/
theorem auto_of_images (hp : PC.Presents rs xs) (a b : List ℕ)
    (ha : checks (PC.mul rs) rs a = true) (hb : checks (PC.mul rs) rs b = true)
    (hab : a.map (PC.eval (PC.mul rs) b) = (List.range rs.length).map (2^·))
    (hba : b.map (PC.eval (PC.mul rs) a) = (List.range rs.length).map (2^·)) :
    ∃ α : Q ≃* Q, xs.map α = a.map (PC.word xs) ∧ xs.map α.symm = b.map (PC.word xs) := by
  let f := hp.lift (hp.rels.of_checks ha)
  let g := hp.lift (hp.rels.of_checks hb)
  have hl := Relations.length hp.rels
  have hid : ((List.range rs.length).map (2^·)).map (PC.word xs) = xs := by
    apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map,List.getElem_range]
    exact PC.word_single xs i h2
  have hf (n : ℕ) : f (PC.word xs n) = PC.word xs (PC.eval (PC.mul rs) a n) := by
    rw [hp.lift_word,Relations.word_eval hp.rels]
  have hg (n : ℕ) : g (PC.word xs n) = PC.word xs (PC.eval (PC.mul rs) b n) := by
    rw [hp.lift_word,Relations.word_eval hp.rels]
  have h1 : g.comp f = MonoidHom.id Q := by
    apply hp.hom_ext_map
    have : xs.map (g.comp f) = (xs.map f).map g := by rw [List.map_map]; rfl
    rw [this,hp.map_lift,List.map_map]
    have : a.map (g ∘ PC.word xs) = (a.map (PC.eval (PC.mul rs) b)).map (PC.word xs) := by
      rw [List.map_map]; exact List.map_congr_left fun n _ => hg n
    rw [this,hab,hid]
    exact (List.map_id xs).symm
  have h2 : f.comp g = MonoidHom.id Q := by
    apply hp.hom_ext_map
    have : xs.map (f.comp g) = (xs.map g).map f := by rw [List.map_map]; rfl
    rw [this,hp.map_lift,List.map_map]
    have : b.map (f ∘ PC.word xs) = (b.map (PC.eval (PC.mul rs) a)).map (PC.word xs) := by
      rw [List.map_map]; exact List.map_congr_left fun n _ => hf n
    rw [this,hba,hid]
    exact (List.map_id xs).symm
  exact ⟨MonoidHom.toMulEquiv f g h1 h2,hp.map_lift (hp.rels.of_checks ha),
    hp.map_lift (hp.rels.of_checks hb)⟩

/-- Bilderliste eines Produkts gelisteter Automorphismen. -/
def imgs (rs : Code) (S : List (List ℕ)) : List ℕ → List ℕ
  | [] => (List.range rs.length).map (2^·)
  | i::w => (imgs rs S w).map (PC.eval (PC.mul rs) (S.getD i []))

theorem imgs_mem (hp : PC.Presents rs xs) (S : List (List ℕ)) (H : Subgroup (Q ≃* Q))
    (hS : ∀ s ∈ S, ∃ α ∈ H, xs.map α = s.map (PC.word xs)) (w : List ℕ) (hw : ∀ i ∈ w, i < S.length) :
    ∃ α ∈ H, xs.map α = (imgs rs S w).map (PC.word xs) := by
  have hl := Relations.length hp.rels
  induction w with
  | nil =>
    refine ⟨1,H.one_mem,?_⟩
    apply List.ext_getElem (by simp [imgs,hl])
    intro i h1 h2
    simp only [imgs,List.getElem_map,List.getElem_range]
    exact (PC.word_single xs i (by simpa using h1)).symm
  | cons i w ih =>
    obtain ⟨β,hβ,hb⟩ := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hi := hw i List.mem_cons_self
    obtain ⟨α,hα,ha⟩ := hS S[i] (List.getElem_mem hi)
    refine ⟨α*β,H.mul_mem hα hβ,?_⟩
    have h1 : xs.map (α*β) = (xs.map β).map α := by rw [List.map_map]; rfl
    rw [h1,hb,imgs,List.map_map,List.map_map]
    refine List.map_congr_left fun n _ => ?_
    have hg : S.getD i [] = S[i] := by simp [List.getD_eq_getElem?_getD,hi]
    simp only [Function.comp_apply,hg]
    rw [Relations.word_eval hp.rels,← ha]
    exact (PC.word_map α.toMonoidHom xs n).symm

/-- Prüfung einer Stufe. keep n: Bild ist mit der Wirkung verträglich. -/
def levelOk (rs : Code) (S : List (List ℕ)) (keep : ℕ → Bool) (k : ℕ)
    (ws : List (List ℕ)) (ts : List (List ℕ × List ℕ)) : Bool :=
  let R := ws.map (imgs rs S)
  ws.all (fun w => w.all (· < S.length)) &&
  R.all (fun r => (List.range k).all fun j => r.getD j 0 == 2^j) &&
  (List.range (2^rs.length)).all fun n =>
    (keep n != keep (2^k)) || R.any (fun r => r.getD k 0 == n) || ts.any fun t => !agree rs (pre k (2^k)) (pre k n) t

theorem level_step (hb : Bounded rs) (hp : PC.Presents rs xs) (S : List (List ℕ))
    (H : Subgroup (Q ≃* Q)) (hS : ∀ s ∈ S, ∃ α ∈ H, xs.map α = s.map (PC.word xs))
    (keep : ℕ → Bool) (K : Q → Prop) (hk : ∀ n < 2^rs.length, keep n = true ↔ K (PC.word xs n))
    (k : ℕ) (hkn : k < rs.length) (ws : List (List ℕ)) (ts : List (List ℕ × List ℕ))
    (h : levelOk rs S keep k ws ts = true) (α : Q ≃* Q) (hα : ∀ x, K (α x) ↔ K x)
    (hfix : ∀ j < k, α (PC.word xs (2^j)) = PC.word xs (2^j)) :
    ∃ β ∈ H, ∀ j < k+1, (β⁻¹*α) (PC.word xs (2^j)) = PC.word xs (2^j) := by
  simp only [levelOk,Bool.and_eq_true,List.all_eq_true,List.mem_map,List.mem_range,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq,beq_iff_eq,bne_iff_ne,exists_exists_and_eq_and,Bool.not_eq_true'] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨n',hn'⟩ := hp.exists_word_eq (α (PC.word xs (2^k)))
  obtain ⟨n,hn,hw⟩ : ∃ n < 2^rs.length, PC.word xs n = α (PC.word xs (2^k)) :=
    ⟨n' % 2^rs.length,Nat.mod_lt _ (Nat.two_pow_pos _),by rw [Relations.word_mod_code hp.rels,hn']⟩
  have hp2 {j : ℕ} (hj : j < rs.length) : 2^j < 2^rs.length := Nat.pow_lt_pow_right one_lt_two hj
  rcases h3 n hn with (h4 | ⟨w,hwm,h4⟩) | ⟨t,-,h4⟩
  · exfalso; apply h4
    have h5 := hk n hn
    rw [hw] at h5
    exact Bool.eq_iff_iff.mpr (h5.trans ((hα _).trans (hk _ (hp2 hkn)).symm))
  · obtain ⟨β,hβ,he⟩ := imgs_mem hp S H hS w (h1 w hwm)
    have hl := Relations.length hp.rels
    have hv (j : ℕ) (hj : j < rs.length) :
        β (PC.word xs (2^j)) = PC.word xs ((imgs rs S w).getD j 0) := by
      have hj' : j < xs.length := hl ▸ hj
      have h5 := congrArg (fun l => l[j]?) he
      have hlen : j < (imgs rs S w).length := by
        have := congrArg List.length he
        simp only [List.length_map] at this
        exact this ▸ hj'
      simp only [List.getElem?_map,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hlen,
        Option.map_some,Option.some.injEq] at h5
      rw [PC.word_single xs j hj',h5]
      simp [List.getD_eq_getElem?_getD,hlen]
    refine ⟨β,hβ,fun j hj => ?_⟩
    change β.symm (α _) = _
    rw [MulEquiv.symm_apply_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [hfix j hj,hv j (hj.trans hkn),h2 w hwm j hj]
    · rw [hv j hkn,h4,hw]
  · exfalso
    have key := agree_of_auto hb hp α (pre k (2^k)) (pre k n) (by
        intro x hx
        simp only [pre,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at hx
        rcases hx with ⟨j,hj,rfl⟩ | rfl
        · exact hp2 (hj.trans hkn)
        · exact hp2 hkn) (by
        intro x hx
        simp only [pre,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at hx
        rcases hx with ⟨j,hj,rfl⟩ | rfl
        · exact hp2 (hj.trans hkn)
        · exact hn) (by
        intro i
        rcases lt_trichotomy i k with hi | rfl | hi
        · simp [pre,List.getD_eq_getElem?_getD,List.getElem?_append_left,hi,hfix i hi]
        · simp [pre,List.getD_eq_getElem?_getD,hw]
        · have : ∀ m, (pre k m).getD i 0 = 0 := fun m => by
            rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp [pre]; omega)]; rfl
          rw [this,this,PC.word_zero,map_one]) t
    rw [h4] at key
    exact Bool.false_ne_true key

/-- Alle Stufen nacheinander. -/
def levelsOk (rs : Code) (S : List (List ℕ)) (keep : ℕ → Bool) :
    ℕ → List (List (List ℕ) × List (List ℕ × List ℕ)) → Bool
  | _,[] => true
  | k,l::ls => levelOk rs S keep k l.1 l.2 && levelsOk rs S keep (k+1) ls

/-- Vollständigkeit: H enthält jeden Automorphismus, der K erhält. defs drückt alle Erzeuger durch
die ersten d aus. -/
theorem auto_complete (hb : Bounded rs) (hp : PC.Presents rs xs) (S : List (List ℕ))
    (H : Subgroup (Q ≃* Q)) (hS : ∀ s ∈ S, ∃ α ∈ H, xs.map α = s.map (PC.word xs))
    (keep : ℕ → Bool) (K : Q → Prop) (hk : ∀ n < 2^rs.length, keep n = true ↔ K (PC.word xs n))
    (hHK : ∀ β ∈ H, ∀ x, K (β x) ↔ K x) (defs : List (List ℕ)) (d : ℕ) (hd : d ≤ rs.length)
    (hdefs : defs.map (wcode rs ((List.range d).map (2^·))) = (List.range rs.length).map (2^·)) :
    ∀ (ls : List (List (List ℕ) × List (List ℕ × List ℕ))) (k : ℕ), k + ls.length = d →
      levelsOk rs S keep k ls = true → ∀ α : Q ≃* Q, (∀ x, K (α x) ↔ K x) →
      (∀ j < k, α (PC.word xs (2^j)) = PC.word xs (2^j)) → α ∈ H
  | [],k,hkd,_,α,_,hfix => by
    have hkd' : k = d := hkd
    subst hkd'
    have hl := Relations.length hp.rels
    have : α = 1 := by
      apply MulEquiv.toMonoidHom_injective
      apply hp.hom_ext_getElem
      intro j hj
      have h1 : j < rs.length := hl ▸ hj
      have h2 := congrArg (fun l => l[j]?) hdefs
      have h3 : j < defs.length := by
        have := congrArg List.length hdefs
        simp only [List.length_map,List.length_range] at this
        omega
      simp only [List.getElem?_map,List.getElem?_eq_getElem h3,List.getElem?_range h1,
        Option.map_some,Option.some.injEq] at h2
      change α xs[j] = xs[j]
      rw [← PC.word_single xs j hj,← h2,wcode_word hp,map_list_prod,List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      by_cases hi : i < k
      · simp [List.getD_eq_getElem?_getD,hi,hfix i hi]
      · simp [List.getD_eq_getElem?_getD,hi,PC.word_zero]
    rw [this]; exact H.one_mem
  | l::ls,k,hkd,hc,α,hα,hfix => by
    rw [levelsOk,Bool.and_eq_true] at hc
    rw [List.length_cons] at hkd
    obtain ⟨β,hβ,h1⟩ := level_step hb hp S H hS keep K hk k (by omega) l.1 l.2 hc.1 α hα hfix
    have h2 := auto_complete hb hp S H hS keep K hk hHK defs d hd hdefs ls (k+1) (by omega) hc.2
      (β⁻¹*α) (fun x => (hHK β⁻¹ (H.inv_mem hβ) (α x)).trans (hα x)) h1
    have := H.mul_mem hβ h2
    rwa [mul_inv_cancel_left] at this

end Gruppen2048.Fifth
