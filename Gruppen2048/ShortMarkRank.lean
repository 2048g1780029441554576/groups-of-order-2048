module
public import Gruppen2048.ShortNextFormsBase
public import Gruppen2048.FifthPair

/-! Die beiden unabhängigen Marken lassen sich auf den komprimierten
H²-Koordinaten prüfen. Die Proben benutzen alle letzten Erzeuger. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC Ext Descent State Sym ShortNextForms
open scoped commutatorElement
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q A : Type} [Group Q] [AddCommGroup A] {E : Md A} {O : Op A} {N : Act}
  {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs cs : List ℕ}
  {J m : ℕ} {UP UB : List UC} {D : Dat} {μ ν : A →+ ZMod 2}

theorem probe_values (F : Sym.Frame O φ rs xs gs J) (f : cocycles φ)
    (hc : ∀ c ∈ cs, c < rs.length) (hs : ∀ p ∈ probes rs gs cs, Sym.Same p = true)
    (p : Eqn) (hp : p ∈ probes rs gs cs) :
    ∃ u ∈ ShortNextRank.samples f xs (last xs cs), u.a = Sym.ev O J (tl rs xs f) (Sym.diff p) := by
  have hl := Relations.length F.pres.rels
  have hm := Sym.smul_val F.small _ _ (F.trel f)
  have hg (j : ℕ) (hj : j < rs.length) :
      Sym.val O J (tl rs xs f) (incHom f) (xs.map (sec f)) (gen j) = sec f (PC.word xs (2^j)) := by
    simp only [gen,Sym.val,Sym.ev_zero,ofAdd_zero,map_one,one_mul]
    rw [PC.word_single _ j (by simpa [hl] using hj),PC.word_single xs j (hl ▸ hj),List.getElem_map]
  have hone : Sym.val O J (tl rs xs f) (incHom f) (xs.map (sec f)) ((((0,0),0),0) : Point) = 1 := by
    simp [Sym.val,Sym.ev_zero,PC.word_zero]
  have e := Sym.diff_val (O := O) (J := J) (t := tl rs xs f) (ι := incHom f) (xs.map (sec f)) p (hs p hp)
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
  have hmem : PC.word xs (2^j) ∈ last xs cs := List.mem_map.mpr ⟨j,hj,rfl⟩
  rcases List.mem_cons.mp hp with rfl | hu
  · refine ⟨_,List.mem_flatMap.mpr ⟨_,hmem,List.mem_cons_self⟩,?_⟩
    simp only [product,hm,hg j (hc j hj),hone,inv_one,mul_one] at e
    rw [pow_two]
    exact congrArg Ext.a e
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    have hk' := List.mem_range.mp hk
    have hw : k < xs.length := hl ▸ hk'
    refine ⟨_,List.mem_flatMap.mpr ⟨_,hmem,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨xs[k],List.getElem_mem _,rfl⟩)⟩,?_⟩
    simp only [product,hm,hg j (hc j hj),hg k hk',PC.word_single xs k hw,mul_inv_rev,← mul_assoc] at e
    rw [commutatorElement_def]
    exact congrArg Ext.a e

structure Checks (rs : Code) (gs cs : List ℕ) (J L : ℕ) (UA : List UC) : Prop where
  low : ∀ u ∈ cs, u < rs.length
  same : (probes rs gs cs).all Sym.Same = true
  len : (probes rs gs cs).length = L
  ua : ucols J ((probes rs gs cs).map Sym.diff) = UA

variable {L : ℕ} {UA : List UC}

theorem equal_raw (F : Sym.Frame O φ rs xs gs J) (f : cocycles φ) (H : Checks rs gs cs J L UA)
    (a b : ℕ)
    (ha : ∀ k (hk : k < (probes rs gs cs).length),
      μ (Sym.ev O J (tl rs xs f) (Sym.diff (probes rs gs cs)[k])) = mbit a k)
    (hb : ∀ k (hk : k < (probes rs gs cs).length),
      ν (Sym.ev O J (tl rs xs f) (Sym.diff (probes rs gs cs)[k])) = mbit b k) :
    ShortNextRank.mark f xs (last xs cs) μ = ShortNextRank.mark f xs (last xs cs) ν ↔
      a % 2^L = b % 2^L := by
  rw [ShortNextRank.mark,ShortNextRank.mark,ShortNextRank.encode_eq]
  have hs := List.all_eq_true.mp H.same
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_mod_two_pow]
    by_cases hk : k < L
    · have hk' : k < (probes rs gs cs).length := H.len ▸ hk
      obtain ⟨u,hu,he⟩ := probe_values F f H.low hs _ (List.getElem_mem hk')
      have hx := h u hu
      rw [he,ha k hk',hb k hk'] at hx
      simp only [hk,decide_true,Bool.true_and]
      unfold mbit at hx
      cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp_all only [ite_true,ite_false,
        Bool.false_eq_true,one_ne_zero,zero_ne_one,not_false_eq_true]
    · simp [hk]
  · intro he u hu
    obtain ⟨p,hp,e⟩ := sample_values F f H.low hs u hu
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hp
    rw [e,ha k hk,hb k hk]
    have h := congrArg (fun z => z.testBit k) he
    simp only [Nat.testBit_mod_two_pow,show k < L by rw [← H.len]; exact hk,decide_true,Bool.true_and] at h
    simp only [mbit,h]

#print axioms equal_raw
end Gruppen2048.Fifth.ShortMark
