module

public import Gruppen2048.LayerRootName

/-! Disjoint consecutive label intervals allow independent small certificates. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Layer.Root

open Third Third.Pairing Third.Wide Third.Support Orb

variable {d e h k m n r t u i j p : ℕ} {s : Family d e} {M : List PQ} {l : Rays}
  {A : Datum d e h} {w : Wire} {f : ℕ → ℕ}
  {a : Fin m → Frame d e h k} {b : Fin n → Frame d e h k}

structure Packet (s : Family d e) (l : Rays) (f : ℕ → ℕ) (i j r : ℕ)
    (a : Fin m → Frame d e h k) : Prop where
  le : i ≤ j
  sep : Separate a
  eq : ∀ x, (a x).1.s = s
  atFrame : ∀ x, label s l f (a x).1 ∈ Set.Ico i j
  planes : ∃ V : Fin r → Planes s h, Function.Injective V ∧
    ∀ x, label s l f (datum (V x)) ∈ Set.Ico i j ∧ Orb.Above a (datum (V x))

theorem Packet.zero (s : Family d e) (l : Rays) (f : ℕ → ℕ) (i : ℕ) :
    Packet s l f i i 0 (Fin.elim0 : Fin 0 → Frame d e h k) :=
  ⟨le_rfl,fun x => x.elim0,fun x => x.elim0,fun x => x.elim0,
    Fin.elim0,fun x => x.elim0,fun x => x.elim0⟩

theorem Packet.atom (valid : ∀ x ∈ M, Change s x) (ha : A.s = s) (hw : w.Fits A.S A.B)
    (hb : Assembly a (fun _ : Fin 1 => A)) (he : label s l f A = i) :
    Packet s l f i (i+1) (tags h M l w).length a := by
  have hm : label s l f A ∈ Set.Ico i (i+1) := by rw [he]; exact ⟨le_rfl,Nat.lt_succ_self _⟩
  have hf (x) : (a x).1 = A := (hb.lower x).choose_spec
  refine ⟨Nat.le_succ _,hb.separate (fun x y _ _ => Subsingleton.elim x y),
    fun x => by rw [hf,ha],fun x => by rw [hf]; exact hm,?_⟩
  choose x hx hv using fun z => mem_tags.mp ((tags h M l w).get_mem z)
  have hg (z) (y) : pick e (x z).2 (quad s y) = quad A.s (pick d (x z).1 y) := by
    rw [ha]
    exact (valid _ (hx z)).quad_eq y
  choose V Z hz using fun z => lift_parent s A _ _ (hg z)
  have hv' (z) : mark (low (datum (V z))) 1 1 l = (tags h M l w).get z :=
    (low_mark (hz z) l).trans ((tag_eq (a := low A) hw (valid _ (hx z)).p
      (valid _ (hx z)).q l).trans (hv z))
  refine ⟨V,?_,fun z => ⟨by rw [label_eq (hz z)]; exact hm,
      (hb.above 0).transport (hz z)⟩⟩
  intro x y heq
  have hn : (tags h M l w).Nodup := List.nodup_eraseDups
  apply hn.get_inj_iff.mp
  rw [← hv',← hv',heq]

theorem Packet.one (act : Action s M) (ha : A.s = s) (hw : w.Fits A.S A.B)
    (hb : Assembly a (fun _ : Fin 1 => A)) (hi : f (largest (tags h M l w)) = i) :
    Packet s l f i (i+1) (tags h M l w).length a :=
  Packet.atom act.valid ha hw hb ((label_of_wire act ha hw l f).trans hi)

theorem Packet.join (ha : Packet s l f i j r a) (hb : Packet s l f j p t b) :
    Packet s l f i p (r+t) (Fin.append a b) := by
  have left {z} (hz : z ∈ Set.Ico i j) : z ∈ Set.Ico i p := ⟨hz.1,hz.2.trans_le hb.le⟩
  have right {z} (hz : z ∈ Set.Ico j p) : z ∈ Set.Ico i p := ⟨ha.le.trans hz.1,hz.2⟩
  have no (x y P) (hl : Link (a x) (b y) P) : False := by
    obtain ⟨Q,Z,_,hg,_,_⟩ := hl
    have hh := (ha.atFrame x).2
    rw [label_eq hg] at hh
    exact (Nat.not_lt_of_le (hb.atFrame y).1) hh
  refine ⟨ha.le.trans hb.le,?_,?_,?_,?_⟩
  · intro x y
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro P hp
    · exact congrArg (Fin.castAdd n) (ha.sep _ _ P hp)
    · exact (no _ _ P hp).elim
    · exact (no _ _ _ hp.symm).elim
    · exact congrArg (Fin.natAdd m) (hb.sep _ _ P hp)
  · intro x
    induction x using Fin.addCases
    · rw [Fin.append_left,ha.eq]
    · rw [Fin.append_right,hb.eq]
  · intro x
    induction x using Fin.addCases
    · rw [Fin.append_left]; exact left (ha.atFrame _)
    · rw [Fin.append_right]; exact right (hb.atFrame _)
  · obtain ⟨V,hV,uV⟩ := ha.planes
    obtain ⟨W,hW,uW⟩ := hb.planes
    have apart (x y) (hxy : V x = W y) : False := by
      have hh := (uV x).1.2
      rw [hxy] at hh
      exact (Nat.not_lt_of_le (uW y).1.1) hh
    refine ⟨Fin.append V W,?_,?_⟩
    · intro x y
      induction x using Fin.addCases <;> induction y using Fin.addCases <;>
        simp only [Fin.append_left,Fin.append_right] <;> intro hh
      · exact congrArg (Fin.castAdd t) (hV hh)
      · exact (apart _ _ hh).elim
      · exact (apart _ _ hh.symm).elim
      · exact congrArg (Fin.natAdd r) (hW hh)
    · intro x
      induction x using Fin.addCases with
      | left x =>
        rw [Fin.append_left]
        refine ⟨left (uV x).1,fun v => ?_⟩
        obtain ⟨z,P,hP⟩ := (uV x).2 v
        exact ⟨z.castAdd n,P,by rwa [Fin.append_left]⟩
      | right x =>
        rw [Fin.append_right]
        refine ⟨right (uW x).1,fun v => ?_⟩
        obtain ⟨z,P,hP⟩ := (uW x).2 v
        exact ⟨z.natAdd m,P,by rwa [Fin.append_right]⟩

theorem Packet.block (ha : Packet s l f i j r a) (hd : Module.finrank F (solveSpace s) ≤ n)
    (hw : grass n h ≤ r) : Block a s := by
  refine ⟨?_,ha.sep,ha.eq⟩
  obtain ⟨V,hV,uV⟩ := ha.planes
  intro W
  have hh : Nat.card (Planes s h) ≤ Nat.card (Fin r) := by
    rw [planes_card s h (datum W).solve_bound,Nat.card_fin]
    exact (grass_mono hd h).trans hw
  obtain ⟨z,rfl⟩ := saturate _ hV hh W
  exact (uV z).2

#print axioms Packet.one
#print axioms Packet.join
#print axioms Packet.block

end Gruppen2048.Binary.Fourth.Layer.Root
