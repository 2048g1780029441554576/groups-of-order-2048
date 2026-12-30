module
public import Gruppen2048.ShortNextForms

/-! Eine Tafel symbolischer Gleichungen pro Quotient. Nur die tatsächlich
benutzten Erzeugertripel werden multipliziert. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortNextForms
open Ext PC Gruppen2048.Fifth.Sym
open scoped commutatorElement

set_option maxHeartbeats 4200000
set_option maxRecDepth 65536

structure Table where
  low : List ℕ
  upper : List Form
  marks : List ℕ

abbrev Triple := ℕ × ℕ × ℕ
abbrev Point := Form × ℕ
abbrev Eqn := Point × Point

def gen (j : ℕ) : Point := (((0,0),0),2^j)
def product (rs : Code) (gs : List ℕ) := Sym.smul (Sym.withTails one rs gs 0)
def equation (rs : Code) (gs : List ℕ) (u : Triple) : Eqn :=
  let m := product rs gs
  let a := gen u.1
  let b := gen u.2.1
  let c := gen u.2.2
  (m (m a b) c,m a (m b c))

def probes (rs : Code) (gs cs : List ℕ) : List Eqn :=
  let m := product rs gs
  cs.flatMap fun c =>
    (m (gen c) (gen c),(((0,0),0),0)) ::
    (List.range rs.length).map fun j => (m (gen j) (gen c),m (gen c) (gen j))

def total (raw : List Form) : List ℕ → Form
  | [] => ((0,0),0)
  | j :: js => fplus (raw.getD j ((0,0),0)) (total raw js)

structure Choice where
  triples : List Triple
  low : List ℕ
  upper : List (List ℕ)

def within (n : ℕ) (u : Triple) :=
  Nat.blt u.1 n && Nat.blt u.2.1 n && Nat.blt u.2.2 n

def valid (rs : Code) (gs cs : List ℕ) (w : Choice) (d : Table) : Bool :=
  let es := w.triples.map (equation rs gs)
  let ms := probes rs gs cs
  let raw := es.map Sym.diff
  let lows := w.low.map fun j => (raw.getD j ((0,0),0)).1.1
  let highs := w.upper.map (total raw)
  let marks := ms.map fun p => (Sym.diff p).1.1
  w.triples.all (within rs.length) && (cs.all fun j => Nat.blt j rs.length) &&
    es.all Sym.Same && ms.all Sym.Same &&
    d.low == lows && d.upper == highs && d.marks == marks &&
    d.upper.all fun r => r.1.1 == 0

variable {A Q : Type} [AddCommGroup A] [Group Q] {φ : Q →* AddAut A}
variable {O : Op A} {μ ν : A →+ ZMod 2} {i J : ℕ}
variable {rs : Code} {xs : List Q} {gs cs : List ℕ} {w : Choice} {d : Table}

theorem mem_eq (u : Triple) (h : within rs.length u = true) :
    equation rs gs u ∈ Sym.triples (product rs gs) rs.length := by
  simp only [within,Bool.and_eq_true,Nat.blt_eq] at h
  simp only [Sym.triples,List.mem_flatMap,List.mem_map]
  exact ⟨_,⟨u.1,List.mem_range.mpr h.1.1,rfl⟩,_,⟨u.2.1,List.mem_range.mpr h.1.2,rfl⟩,
    _,⟨u.2.2,List.mem_range.mpr h.2,rfl⟩,rfl⟩

theorem get_zero {raw : List Form} {t : ℕ → A} (hz : ∀ F ∈ raw, Sym.ev O J t F = 0)
    (j : ℕ) : Sym.ev O J t (raw.getD j ((0,0),0)) = 0 := by
  by_cases hj : j < raw.length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    exact hz _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
    exact Sym.ev_zero _ _ _

theorem total_zero {raw : List Form} {t : ℕ → A} (hz : ∀ F ∈ raw, Sym.ev O J t F = 0)
    (js : List ℕ) : Sym.ev O J t (total raw js) = 0 := by
  induction js with
  | nil => exact Sym.ev_zero _ _ _
  | cons j js ih => rw [total,Sym.ev_plus,get_zero hz,ih,zero_add]

def last (xs : List Q) (cs : List ℕ) := cs.map fun c => PC.word xs (2^c)

structure Sound (d : Table) (μ ν : A →+ ZMod 2) (i J : ℕ) (t : ℕ → A)
    (f : cocycles φ) (xs : List Q) (cs : List ℕ) : Prop where
  low : ∀ a ∈ d.low, dot μ J t a = 0 ∧ dot ν J t a = 0
  upper : ∀ a ∈ d.upper, Holds μ ν J t (high a i)
  marks : ∀ u ∈ ShortNextRank.samples f xs (last xs cs),
    ∃ a ∈ d.marks, μ u.a = dot μ J t a ∧ ν u.a = dot ν J t a

theorem sample_values (F : Sym.Frame O φ rs xs gs J) (f : cocycles φ)
    (hc : ∀ c ∈ cs, c < rs.length) (hs : ∀ p ∈ probes rs gs cs, Sym.Same p = true)
    (u : Ext f) (hu : u ∈ ShortNextRank.samples f xs (last xs cs)) :
    ∃ p ∈ probes rs gs cs, u.a = Sym.ev O J (tl rs xs f) (Sym.diff p) := by
  have hl := Relations.length F.pres.rels
  have hm := Sym.smul_val F.small _ _ (F.trel f)
  have hg (j : ℕ) (hj : j < rs.length) :
      Sym.val O J (tl rs xs f) (incHom f) (xs.map (sec f)) (gen j) = sec f (PC.word xs (2^j)) := by
    simp only [gen,Sym.val,Sym.ev_zero,ofAdd_zero,map_one,one_mul]
    rw [PC.word_single _ j (by simpa [hl] using hj),PC.word_single xs j (hl ▸ hj),List.getElem_map]
  have hone : Sym.val O J (tl rs xs f) (incHom f) (xs.map (sec f)) ((((0,0),0),0) : Point) = 1 := by
    simp [Sym.val,Sym.ev_zero,PC.word_zero]
  have hp (p : Eqn) (h : p ∈ probes rs gs cs) :=
    Sym.diff_val (O := O) (J := J) (t := tl rs xs f) (ι := incHom f) (xs.map (sec f)) p (hs p h)
  obtain ⟨c,hc',hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc'
  rcases List.mem_cons.mp hu with rfl | hu
  · have he : (product rs gs (gen j) (gen j),(((0,0),0),0)) ∈ probes rs gs cs :=
      List.mem_flatMap.mpr ⟨j,hj,List.mem_cons_self⟩
    refine ⟨_,he,?_⟩
    have e := hp _ he
    simp only [product,hm,hg j (hc j hj),hone,inv_one,mul_one] at e
    rw [pow_two]
    exact congrArg Ext.a e
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hx
    have hk' : k < rs.length := hl ▸ hk
    have he : (product rs gs (gen k) (gen j),product rs gs (gen j) (gen k)) ∈ probes rs gs cs :=
      List.mem_flatMap.mpr ⟨j,hj,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk',rfl⟩)⟩
    refine ⟨_,he,?_⟩
    have e := hp _ he
    simp only [product,hm,hg j (hc j hj),hg k hk',PC.word_single xs k hk,mul_inv_rev,← mul_assoc] at e
    rw [commutatorElement_def]
    exact congrArg Ext.a e

theorem sound (D : Data O μ ν i) (F : Sym.Frame O φ rs xs gs J) (f : cocycles φ)
    (h : valid rs gs cs w d = true) : Sound d μ ν i J (tl rs xs f) f xs cs := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,hc⟩,hs⟩,hp⟩,hl⟩,hh⟩,hm⟩,hz⟩ := h
  have eqs : ∀ a ∈ (w.triples.map (equation rs gs)).map Sym.diff,
      Sym.ev O J (tl rs xs f) a = 0 := by
    intro a ha
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
    refine F.consistent f rs.length ?_ (hs p hp')
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp'
    exact mem_eq u (ht u hu)
  constructor
  · intro a ha
    rw [hl] at ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    have hx := get_zero eqs j
    rw [← proj D _ _ _ D.z₁,← proj D _ _ _ D.z₂,hx,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  · intro a ha
    apply high_ok D F.small _ _ (hz a ha)
    rw [hh] at ha
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp ha
    exact total_zero eqs l
  · intro u hu
    obtain ⟨p,hp',e⟩ := sample_values F f hc hp u hu
    refine ⟨(Sym.diff p).1.1,by rw [hm]; exact List.mem_map.mpr ⟨p,hp',rfl⟩,?_⟩
    rw [e,proj D _ _ _ D.z₁,proj D _ _ _ D.z₂]
    exact ⟨rfl,rfl⟩

#print axioms sound
end Gruppen2048.Fifth.ShortNextForms
