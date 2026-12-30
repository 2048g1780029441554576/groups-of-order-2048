module
public import Gruppen2048.ShortMarkLinear

/-! Klassen in einer vorgegebenen Wirkung, bei denen P₃ der Kern ist.
Die Stabilisatorkette darf ungerade Stufen vor den Marken enthalten. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC Ext Descent State Gruppen2048.Fifth.Sym ShortNextForms
open scoped Pointwise
set_option maxHeartbeats 4200000
set_option maxRecDepth 65536
variable {Q A : Type} [Group Q] [AddCommGroup A] {E : Md A} {O : Op A} {N : Act}
  {φ : Q →* AddAut A} {rs : Code} {xs : List Q} {gs cs : List ℕ}
  {J m : ℕ} {UP UB : List UC} {D : Dat} {μ ν : A →+ ZMod 2}
  {L : ℕ} {UA : List UC}

def FullClass (c : Classes φ) : Prop :=
  ∃ f : cocycles φ, QuotientAddGroup.mk f = c ∧ series (Ext f) 3 = (proj f).ker

theorem full_mk (f : cocycles φ) :
    FullClass (QuotientAddGroup.mk f : Classes φ) ↔ series (Ext f) 3 = (proj f).ker := by
  refine ⟨?_,fun h => ⟨f,rfl,h⟩⟩
  rintro ⟨f',h,h'⟩
  obtain ⟨e,he⟩ := (same_iff f' f).mpr ⟨1,by rw [one_smul,h]⟩
  rw [← series_iso e 3,h']
  exact he

theorem pair_count (S : Sp E O N φ rs xs gs J m UP UB D) (T : ShortNextRank.Flags φ μ ν)
    (H : Checks rs gs cs J L UA) (B : ShortNextRank.Base xs (last xs cs))
    {pm pn : ℕ} (hpm : Reads E μ pm) (hpn : Reads E ν pn)
    (K : Sect) (RM RV : List ℕ) (h1 : subOk D.zs.length D.a K = true)
    (h2 : rawOk N J L L pm pn UA D.zs K.mb RM RV = true)
    (ts : List (List UC × Turn)) (hU : ∀ t ∈ ts, Turn1 rs gs t.2.ns J t.1) (ht : turnsOk N J D K ts = true)
    (ps : List (pairs φ × ℕ)) (hps : List.Forall₂ (fun t g => Sym.Fit E rs xs t.2 g) ts ps) (hp : Prim ps)
    (l : List Spot) (hK : ∀ s ∈ l, subOk D.zs.length D.a s.K = true ∧ s.K.k = K.k ∧ s.K.mb = K.mb)
    (h3 : l.all (fun s => spot (ts.map fun t => (t.2.T,t.2.p)) s.K s.y s.cs s.key s.O) = true)
    (h4 : ∀ s ∈ l, St s.K.ks.length s.K.a (s.key.map (dec s.K.ks.length (s.K.ks.length+s.K.a))) s.c)
    (h5 : coverOk K.k (independent L RM RV) (l.map fun s => (s.y,s.O,s.c)) = true) :
    Cnt (cl (ps.map Prod.fst)) {x : Classes φ | FullClass x} (l.map Spot.c).sum := by
  obtain ⟨f,hf⟩ := S.basis
  have hM := S.model hf
  obtain ⟨ρ,hρ⟩ := model_hom hM fun j => mbit (K.mb.getD j 0)
  have HM : State.Marked (Classes φ) D.zs.length D.a _ ρ K := ⟨hM,subF h1,hρ⟩
  simp only [turnsOk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at ht
  have hr : Reps HM.calcs (ts.map fun t => (t.2.T,t.2.p)) ps := by
    rw [Reps,List.forall₂_map_left_iff]
    clear h3 h4 h5 hp
    induction hps with
    | nil => exact .nil
    | @cons t g ts ps h _ ih =>
      refine .cons ⟨?_,h.2.2⟩ (ih (fun t ht => hU t (List.mem_cons_of_mem _ ht)) fun t h => ht t (List.mem_cons_of_mem _ h))
      have a1 := ht t List.mem_cons_self
      have a2 := S.acts hf g.1 t.2.ns g.1.val.2.toAddMonoidHom t.2.B t.1 t.2.T h.2.1 (fun _ => rfl) h.1 (hU t List.mem_cons_self) a1.1
      exact ⟨a2,keeps_of HM a2 a1.2⟩
  have key := HM.count hr (independent L RM RV) (l.map fun s => (s.y,s.O,s.c)) h5 (by
    intro p hq
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
    have h6 := List.all_eq_true.mp h3 s hs
    obtain ⟨k1,k2,k3⟩ := hK s hs
    have HS : State.Marked (Classes φ) D.zs.length D.a _ ρ s.K := ⟨hM,subF k1,by rw [k3]; exact hρ⟩
    have h7 := HS.spot_cnt (es := ts.map fun t => (t.2.T,t.2.p)) hr hp h6 (h4 s hs)
    rw [k2] at h7
    refine ⟨?_,h7⟩
    unfold spot at h6
    split at h6
    · cases h6
    · simp only [Bool.and_eq_true,Nat.blt_eq] at h6; rw [← k2]; exact h6.1)
  rw [List.map_map] at key
  refine Eq.mp (congrArg (fun S => Cnt _ S _) ?_) key
  ext x
  obtain ⟨u,rfl⟩ := hM.surj x
  change _ ↔ FullClass _
  have hRank := rank_ok S T H B hpm hpn HM.ok.l1 h2 hf u
  dsimp only at hRank
  conv_rhs => rw [Sym.class_val,full_mk,hRank]
  constructor
  · rintro ⟨b,hb,h7,h8⟩
    rw [HM.val] at h8
    rw [mbit_inj (HM.lt u) hb h8]; exact h7
  · intro h7; exact ⟨_,HM.lt u,h7,HM.val u⟩

#print axioms pair_count
end Gruppen2048.Fifth.ShortMark
