module

public import Gruppen2048.PcChildSet
public import Gruppen2048.PcMarkStage
public import Gruppen2048.PcBase22Parent
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Summenformel über die Elterngruppen

Die Isomorphietypen mit dem Profil `p ++ [1]` zerfallen nach ihrem
kanonischen Elternquotienten in disjunkte Klassen. Ihre Anzahl ist deshalb
die Summe der Kinderzahlen über paarweise nicht isomorphe Elterncodes.
Elterncodes ohne zulässige Masken dürfen dabei weggelassen werden.
-/

@[expose] public section

namespace Gruppen2048.PC.Plane

open Gruppen2048.Binary

/-! ### Allgemeine Hilfssätze über Listen und Anzahlen -/

/-- Eine paarweise Beziehung darf mit Kenntnis der Listenzugehörigkeit
abgeschwächt werden. -/
theorem childSum_pairwise {β : Type*} {R S : β → β → Prop} {cs : List β}
    (h : ∀ a ∈ cs, ∀ b ∈ cs, R a b → S a b) (hr : cs.Pairwise R) :
    cs.Pairwise S := by
  induction cs with
  | nil => exact List.Pairwise.nil
  | cons a cs ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hr
    exact List.pairwise_cons.mpr
      ⟨fun b hb => h a (by simp) b (by simp [hb]) (h1 b hb),
        ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])) h2⟩

/-- Die Vereinigung einer Liste paarweise disjunkter endlicher Mengen ist
endlich, und ihre Anzahl ist die Summe der einzelnen Anzahlen. -/
theorem childSum_card_list {α β : Type*} (S : β → Set α) (cs : List β)
    (hf : ∀ s ∈ cs, Finite ↥(S s))
    (hd : cs.Pairwise (fun s u => ∀ x, x ∈ S s → x ∈ S u → False)) :
    Finite {x : α // ∃ s ∈ cs, x ∈ S s} ∧
      Nat.card {x : α // ∃ s ∈ cs, x ∈ S s} =
        (cs.map (fun s => Nat.card ↥(S s))).sum := by
  induction cs with
  | nil =>
    have he : IsEmpty {x : α // ∃ s ∈ ([] : List β), x ∈ S s} :=
      ⟨fun x => by
        obtain ⟨s, hs, _⟩ := x.property
        cases hs⟩
    have h0 : Nat.card {x : α // ∃ s ∈ ([] : List β), x ∈ S s} = 0 :=
      Nat.card_of_isEmpty
    exact ⟨inferInstance, h0.trans (by simp)⟩
  | cons s cs ih =>
    obtain ⟨hd₁, hd₂⟩ := List.pairwise_cons.mp hd
    have hfs : Finite ↥(S s) := hf s (by simp)
    obtain ⟨hfr, hcr⟩ := ih (fun u hu => hf u (by simp [hu])) hd₂
    -- Die Vereinigung ist die disjunkte Summe aus Kopf und Rest.
    let f : ↥(S s) ⊕ {x : α // ∃ u ∈ cs, x ∈ S u} →
        {x : α // ∃ u ∈ s :: cs, x ∈ S u} :=
      Sum.elim (fun x => ⟨x.val, s, by simp, x.property⟩)
        (fun x => ⟨x.val, by
          obtain ⟨u, hu, hx⟩ := x.property
          exact ⟨u, List.mem_cons_of_mem s hu, hx⟩⟩)
    have hfb : Function.Bijective f := by
      constructor
      · rintro (x | x) (y | y) h
        · have h₀ := congrArg Subtype.val h
          have h' : x.val = y.val := h₀
          exact congrArg Sum.inl (Subtype.ext h')
        · have h₀ := congrArg Subtype.val h
          have h' : x.val = y.val := h₀
          obtain ⟨u, hu, hy⟩ := y.property
          have hx : x.val ∈ S u := by
            rw [h']
            exact hy
          exact (hd₁ u hu x.val x.property hx).elim
        · have h₀ := congrArg Subtype.val h
          have h' : x.val = y.val := h₀
          obtain ⟨u, hu, hx⟩ := x.property
          have hy : y.val ∈ S u := by
            rw [← h']
            exact hx
          exact (hd₁ u hu y.val y.property hy).elim
        · have h₀ := congrArg Subtype.val h
          have h' : x.val = y.val := h₀
          exact congrArg Sum.inr (Subtype.ext h')
      · rintro ⟨x, u, hu, hx⟩
        rcases List.mem_cons.mp hu with h | hu'
        · have hx' : x ∈ S s := by
            rw [← h]
            exact hx
          exact ⟨Sum.inl ⟨x, hx'⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, u, hu', hx⟩, rfl⟩
    have e : (↥(S s) ⊕ {x : α // ∃ u ∈ cs, x ∈ S u}) ≃
        {x : α // ∃ u ∈ s :: cs, x ∈ S u} := Equiv.ofBijective f hfb
    refine ⟨Finite.of_equiv _ e, ?_⟩
    calc Nat.card {x : α // ∃ u ∈ s :: cs, x ∈ S u}
        = Nat.card (↥(S s) ⊕ {x : α // ∃ u ∈ cs, x ∈ S u}) :=
          (Nat.card_congr e).symm
      _ = Nat.card ↥(S s) + Nat.card {x : α // ∃ u ∈ cs, x ∈ S u} :=
          Nat.card_sum
      _ = ((s :: cs).map (fun s => Nat.card ↥(S s))).sum := by
          rw [hcr, List.map_cons, List.sum_cons]

/-! ### Kinder eines einzelnen Elterncodes -/

/-- Ausgeschriebene Zugehörigkeit zur Kindermenge. -/
theorem childSum_mem {p : List ℕ} {s : Code}
    {z : {t : T // profile t = p ++ [1]}} :
    z ∈ childSet p s ↔ ∃ (a : Law 2048) (b : ℕ),
      isoType a = z.val ∧ HasCode (Carrier a) (liftCode s b) := by
  exact Iff.rfl

/-- Ein Vertreter eines Typs mit Profil `p ++ [1]` hat die passende Gestalt. -/
theorem childSum_shape {p : List ℕ} {x : T} {a : Law 2048}
    (hx : profile x = p ++ [1]) (ha : isoType a = x) :
    HasShape (Carrier a) (p ++ [1]) := by
  rw [← hx, ← ha]
  exact actual_shape a

/-- Der Elternquotient eines Kindes von `s` trägt den Code `s`. -/
theorem childSum_parent {p : List ℕ} {t : Code → ℕ → Bool} {rs : List Code}
    {s : Code} (hs : Stage p t rs) (hm : s ∈ rs) {a : Law 2048} {b : ℕ}
    (hg : HasShape (Carrier a) (p ++ [1]))
    (hc : HasCode (Carrier a) (liftCode s b)) :
    HasCode (Carrier a ⧸ series (Carrier a) p.length) s := by
  obtain ⟨H, hH, hh, hk⟩ := hs.sound s hm
  exact HasCode.parent_unique hg (hs.ready s hm).1 hh hk hc

/-- Jedes Kind von `s` wird bereits durch eine zulässige Maske beschrieben. -/
theorem childSum_viable {p : List ℕ} {t : Code → ℕ → Bool} {rs : List Code}
    {s : Code} (hs : Stage p t rs) (hm : s ∈ rs)
    {z : {t : T // profile t = p ++ [1]}} (hz : z ∈ childSet p s) :
    ∃ (a : Law 2048) (b : ℕ), b ∈ viable s t ∧ isoType a = z.val ∧
      HasCode (Carrier a) (liftCode s b) := by
  obtain ⟨a, b, ha, hc⟩ := childSum_mem.mp hz
  have hg : HasShape (Carrier a) (p ++ [1]) := childSum_shape z.property ha
  have hp := childSum_parent hs hm hg hc
  obtain ⟨c, hcm, hcc⟩ := viable_output_cover (hs.ready s hm) hg hp
  exact ⟨a, c, hcm, ha, hcc⟩

/-- Jeder Elterncode hat nur endlich viele Kinder: Die Masken aus der Liste
der zulässigen Masken legen die Isomorphietypen fest. -/
theorem childSum_finite {p : List ℕ} {t : Code → ℕ → Bool} {rs : List Code}
    {s : Code} (hs : Stage p t rs) (hm : s ∈ rs) :
    Finite ↥(childSet p s) := by
  have key : ∀ z : ↥(childSet p s), ∃ i : Fin (viable s t).length,
      ∃ a : Law 2048, isoType a = z.val.val ∧
        HasCode (Carrier a) (liftCode s ((viable s t).get i)) := by
    intro z
    obtain ⟨a, b, hb, ha, hc⟩ := childSum_viable hs hm z.property
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hb
    exact ⟨i, a, ha, by rw [hi]; exact hc⟩
  choose f a ha hf using key
  -- Gleiche Masken erzwingen isomorphe Vertreter.
  have hinj : Function.Injective f := by
    intro x y h
    have h1 : HasCode (Carrier (a x)) (liftCode s ((viable s t).get (f y))) := by
      rw [← h]
      exact hf x
    have h2 : isoType (a x) = isoType (a y) :=
      (isoType_eq_iff _ _).mpr (h1.equiv (hf y))
    exact Subtype.ext (Subtype.ext ((ha x).symm.trans (h2.trans (ha y))))
  exact Finite.of_injective f hinj

/-! ### Disjunktheit verschiedener Kindermengen -/

/-- Getrennte Codes beschreiben keine gemeinsame Gruppe. -/
theorem childSum_apart {s u : Code} {Q : Type} [Group Q] (h : Apart s u)
    (h1 : HasCode Q s) (h2 : HasCode Q u) : False := by
  have hfin : Finite Q := by
    obtain ⟨_, hp⟩ := h1
    exact hp.finite
  exact h h1 h2

/-- Getrennte Elterncodes haben keine gemeinsamen Kinder. -/
theorem childSum_disjoint {p : List ℕ} {t : Code → ℕ → Bool} {rs : List Code}
    {s u : Code} (hs : Stage p t rs) (hm : s ∈ rs) (hu : u ∈ rs)
    (h : Apart s u) {z : {t : T // profile t = p ++ [1]}}
    (hz : z ∈ childSet p s) (hz' : z ∈ childSet p u) : False := by
  obtain ⟨a, b, ha, hc⟩ := childSum_mem.mp hz
  obtain ⟨a', b', ha', hc'⟩ := childSum_mem.mp hz'
  -- Beide Beschreibungen werden auf denselben Vertreter übertragen.
  obtain ⟨e⟩ := (isoType_eq_iff a' a).mp (ha'.trans ha.symm)
  have hg : HasShape (Carrier a) (p ++ [1]) := childSum_shape z.property ha
  have h1 := childSum_parent hs hm hg hc
  have h2 := childSum_parent hs hu hg (hc'.iso e)
  exact childSum_apart h h1 h2

/-! ### Überdeckung und Summenformel -/

/-- Jeder Typ mit Profil `p ++ [1]` ist Kind eines Codes aus `cs`, sofern
alle weggelassenen Elterncodes keine zulässigen Masken besitzen. -/
theorem childSum_cover {p : List ℕ} {t : Code → ℕ → Bool} {rs cs : List Code}
    (hs : Stage p t rs)
    (hmore : ∀ s ∈ rs, s ∉ cs → viable s t = [])
    (z : {t : T // profile t = p ++ [1]}) :
    ∃ s ∈ cs, z ∈ childSet p s := by
  have hq : ∃ a : Law 2048, isoType a = z.val := Quotient.exists_rep z.val
  obtain ⟨a, ha⟩ := hq
  have hg : HasShape (Carrier a) (p ++ [1]) := childSum_shape z.property ha
  obtain ⟨s, hm, hp⟩ :=
    hs.cover (Carrier a ⧸ series (Carrier a) p.length) hg.parent
  obtain ⟨b, hb, hc⟩ := viable_output_cover (hs.ready s hm) hg hp
  have hsc : s ∈ cs := by
    by_contra hn
    rw [hmore s hm hn] at hb
    cases hb
  exact ⟨s, hsc, childSum_mem.mpr ⟨a, b, ha, hc⟩⟩

/-- Die Zahl der Isomorphietypen mit Profil `p ++ [1]` ist die Summe der
Kinderzahlen über die paarweise getrennten Elterncodes aus `cs`. -/
theorem children_sum {p : List ℕ} {t : Code → ℕ → Bool} {rs cs : List Code}
    (hs : Stage p t rs) (hi : ∀ s ∈ cs, s ∈ rs)
    (hmore : ∀ s ∈ rs, s ∉ cs → viable s t = [])
    (ha : cs.Pairwise Apart) :
    profileCount (p ++ [1]) = (cs.map (fun s => Nat.card ↥(childSet p s))).sum := by
  have hcov : ∀ z : {t : T // profile t = p ++ [1]},
      ∃ s ∈ cs, z ∈ childSet p s := childSum_cover hs hmore
  have hdis : cs.Pairwise
      (fun s u => ∀ z, z ∈ childSet p s → z ∈ childSet p u → False) :=
    childSum_pairwise
      (fun s hsm u hum hsu _ hz hz' =>
        childSum_disjoint hs (hi s hsm) (hi u hum) hsu hz hz') ha
  have hcard := (childSum_card_list (childSet p) cs
    (fun s hsm => childSum_finite hs (hi s hsm)) hdis).2
  -- Wegen der Überdeckung ist die Vereinigung der gesamte Typenraum.
  have e : {t : T // profile t = p ++ [1]} ≃
      {z : {t : T // profile t = p ++ [1]} // ∃ s ∈ cs, z ∈ childSet p s} :=
    ⟨fun z => ⟨z, hcov z⟩, fun z => z.val, fun _ => rfl, fun _ => rfl⟩
  have h0 : profileCount (p ++ [1]) =
      Nat.card {z : {t : T // profile t = p ++ [1]} //
        ∃ s ∈ cs, z ∈ childSet p s} := Nat.card_congr e
  exact h0.trans hcard

end Gruppen2048.PC.Plane
