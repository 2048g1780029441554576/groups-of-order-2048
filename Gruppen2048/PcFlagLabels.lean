module

public import Gruppen2048.Pc422BaseFlag
public import Gruppen2048.PcBalancedIndex
public import Gruppen2048.PcFastInterface

/-!
# Ausführbare Prüfung nummerierter Fahnen

Die Nummernliste jedes benutzten Vertreters wird genau einmal geprüft. Danach
genügen für jede Fahne wenige Zugriffe über explizite Stellen. An Vertreter,
die nie abgefragt werden, wird keine Bedingung gestellt.

Für Zugriffe über balancierte Bäume ist `takeIndex_eq xs` unmittelbar ein
Beweis von `LookupOf (takeIndex xs) xs`.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

variable {rs : Code} {vs : List ℕ} {a : Atlas}

/-! ## Zugriff über eine explizite Stelle -/

/-- An der Stelle `k` der Nachschlagetabelle steht der Eintrag `x`. -/
def labelHit {α : Type} [DecidableEq α] (f : ℕ → Option α) (k : ℕ) (x : α) : Bool :=
  match f k with
  | some y => decide (y = x)
  | none => false

theorem mem_of_lookup {α : Type} {f : ℕ → Option α} {xs : List α}
    (h : LookupOf f xs) {k : ℕ} {x : α} (e : f k = some x) : x ∈ xs :=
  List.mem_of_getElem? ((h k).symm.trans e)

theorem labelHit_mem {α : Type} [DecidableEq α] {f : ℕ → Option α} {xs : List α}
    (h : LookupOf f xs) {k : ℕ} {x : α} (e : labelHit f k x = true) : x ∈ xs := by
  cases hf : f k with
  | none => exact absurd e (by simp [labelHit, hf])
  | some y =>
    have hy : y = x := by simpa [labelHit, hf] using e
    exact mem_of_lookup h (hf.trans (congrArg some hy))

/-! ## Einmalige Prüfung der Nummernlisten -/

/-- Daten zu einem Vertreter `root`. Die Funktion `num` liefert für eine
nummerierte Gerade ihre um eins erhöhte Nummer und sonst üblicherweise null.
Die Liste `idx` nennt die Stellen der Geraden in der Gesamtliste, und `tag`
ist der schnelle Zugriff auf die Nummernliste. -/
structure RootLabel where
  root : ℕ
  num : ℕ → ℕ
  idx : List ℕ
  tag : ℕ → Option (ℕ × ℕ)

/-- Gemeinsame Prüfung einer Nummernliste gegen Stellen und Nummernfunktion. -/
def tagCheck (look : ℕ → Option ℕ) (f : ℕ → ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: cs, k :: ks =>
    labelHit look k x.1 && (f x.1 == x.2 + 1) && tagCheck look f cs ks

theorem tagCheck_sound {look : ℕ → Option ℕ} {f : ℕ → ℕ} (hv : LookupOf look vs)
    {cs : List (ℕ × ℕ)} {ks : List ℕ} (h : tagCheck look f cs ks = true) :
    ∀ x ∈ cs, x.1 ∈ vs ∧ f x.1 = x.2 + 1 := by
  induction cs generalizing ks with
  | nil => intro x hx; cases hx
  | cons y cs ih =>
    cases ks with
    | nil => simp [tagCheck] at h
    | cons k ks =>
      simp only [tagCheck, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hk, hf⟩, hr⟩ := h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨labelHit_mem hv hk, hf⟩
      · exact ih hr x hx

/-- Die Daten eines Vertreters passen zum Atlas. -/
structure RootLabel.Good (vs : List ℕ) (a : Atlas) (c : RootLabel) : Prop where
  tags : ∀ x ∈ a.tags c.root, x.1 ∈ vs ∧ c.num x.1 = x.2 + 1
  look : LookupOf c.tag (a.tags c.root)

def RootLabel.check (look : ℕ → Option ℕ) (a : Atlas) (c : RootLabel) : Bool :=
  tagCheck look c.num (a.tags c.root) c.idx

theorem RootLabel.good {look : ℕ → Option ℕ} {c : RootLabel}
    (hv : LookupOf look vs) (ht : LookupOf c.tag (a.tags c.root))
    (h : c.check look a = true) : c.Good vs a :=
  ⟨tagCheck_sound hv h, ht⟩

/-- Alle aufgeführten Vertreter sind geprüft. -/
def RootsGood (vs : List ℕ) (a : Atlas) (cs : List RootLabel) : Prop :=
  ∀ c ∈ cs, c.Good vs a

theorem RootsGood.nil : RootsGood vs a [] := by
  intro c hc
  cases hc

theorem RootsGood.cons {c : RootLabel} {cs : List RootLabel}
    (h : c.Good vs a) (hs : RootsGood vs a cs) : RootsGood vs a (c :: cs) := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact h
  · exact hs d hd

/-- Getrennt geprüfte Blöcke lassen sich zusammensetzen. -/
theorem RootsGood.append {cs ds : List RootLabel}
    (h : RootsGood vs a cs) (k : RootsGood vs a ds) : RootsGood vs a (cs ++ ds) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · exact k c hc

/-- Eine einzige Prüfung für eine ganze Liste von Vertretern. -/
theorem rootsGood_of_check {look : ℕ → Option ℕ} {cs : List RootLabel}
    (hv : LookupOf look vs) (ht : ∀ c ∈ cs, LookupOf c.tag (a.tags c.root))
    (h : cs.all (fun c => c.check look a) = true) : RootsGood vs a cs := by
  intro c hc
  exact RootLabel.good hv (ht c hc) (List.all_eq_true.1 h c hc)

/-! ## Anfang einer Fahne -/

/-- Prüfung des normierten Anfangs `s`. Die Zahl `k` ist die Stelle des
zugehörigen Vertreters in der Liste der geprüften Vertreter. -/
def startCheck (rs : Code) (a : Atlas) (cert : ℕ → Option RootLabel)
    (ps : List ℕ) (i s k : ℕ) : Bool :=
  match cert k with
  | some c =>
    (c.root == (a.state s).root) && decide (s ∈ ps) &&
      ((a.state s).norm == ident rs.length) &&
      ps.all (fun v => c.num v == 0 || c.num v == i + 1)
  | none => false

theorem startCheck_sound {cert : ℕ → Option RootLabel} {cs : List RootLabel}
    (hc : LookupOf cert cs) (hg : RootsGood vs a cs)
    {bs ps : List ℕ} {i s k : ℕ} (hp : (combos bs).tail = ps)
    (h : startCheck rs a cert ps i s k = true) : Starts rs vs a bs i := by
  subst hp
  cases hk : cert k with
  | none => simp [startCheck, hk] at h
  | some c =>
    simp only [startCheck, hk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hr, hs⟩, hn⟩, hv⟩ := h
    have gc : c.Good vs a := hg c (mem_of_lookup hc hk)
    unfold Starts
    refine ⟨s, hs, hn, ?_⟩
    intro x hx
    rw [← hr] at hx
    obtain ⟨hxv, hf⟩ := gc.tags x hx
    refine ⟨hxv, fun hxp => ?_⟩
    rcases hv x.1 hxp with h0 | h1
    · omega
    · omega

/-! ## Ende einer Fahne -/

/-- Zug zu einer möglichen ersten Geraden. `rootIdx` ist die Stelle des
Vertreters, `tagIdx` die Stelle von `(move.dst, i)` in dessen Nummernliste. -/
structure EndLabel where
  move : LineMove
  rootIdx : ℕ
  tagIdx : ℕ

def endCheck (rs : Code) (a : Atlas) (cert : ℕ → Option RootLabel)
    (ps : List ℕ) (i s : ℕ) (e : EndLabel) : Bool :=
  match cert e.rootIdx with
  | some c =>
    (c.root == (a.state s).root) && decide (e.move.src ∈ ps) &&
      labelHit c.tag e.tagIdx (e.move.dst, i) &&
      e.move.valid rs (a.state s).norm
  | none => false

theorem endCheck_sound {cert : ℕ → Option RootLabel} {cs : List RootLabel}
    (hc : LookupOf cert cs) (hg : RootsGood vs a cs) (hb : Bounded rs)
    {ps : List ℕ} {i s : ℕ} {e : EndLabel}
    (h : endCheck rs a cert ps i s e = true) :
    ∃ t ∈ ps, ∃ b, (b, i) ∈ a.tags (a.state s).root ∧
      Sends rs (a.state s).norm t b := by
  cases hk : cert e.rootIdx with
  | none => simp [endCheck, hk] at h
  | some c =>
    simp only [endCheck, hk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hr, hs⟩, ht⟩, hm⟩ := h
    have gc : c.Good vs a := hg c (mem_of_lookup hc hk)
    refine ⟨e.move.src, hs, e.move.dst, ?_, ?_⟩
    · rw [← hr]
      exact labelHit_mem gc.look ht
    · intro G H _ _ φ xs hl
      exact LineMove.apply hm hb hl

/-- Für jede Gerade der ersten Liste wird ein eigener Zug geprüft. -/
def endsCheck (rs : Code) (a : Atlas) (cert : ℕ → Option RootLabel)
    (ps : List ℕ) (i : ℕ) : List ℕ → List EndLabel → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: ss, e :: es =>
    endCheck rs a cert ps i s e && endsCheck rs a cert ps i ss es

theorem endsCheck_get {cert : ℕ → Option RootLabel} {ps ss : List ℕ} {i : ℕ}
    {es : List EndLabel} (h : endsCheck rs a cert ps i ss es = true) :
    ∀ s ∈ ss, ∃ e, endCheck rs a cert ps i s e = true := by
  induction ss generalizing es with
  | nil => intro s hs; cases hs
  | cons t ss ih =>
    cases es with
    | nil => simp [endsCheck] at h
    | cons e es =>
      simp only [endsCheck, Bool.and_eq_true] at h
      obtain ⟨he, hr⟩ := h
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact ⟨e, he⟩
      · exact ih hr s hs

theorem endsCheck_sound {cert : ℕ → Option RootLabel} {cs : List RootLabel}
    (hc : LookupOf cert cs) (hg : RootsGood vs a cs) (hb : Bounded rs)
    {bs ps : List ℕ} {i : ℕ} {es : List EndLabel} (hp : (combos bs).tail = ps)
    (h : endsCheck rs a cert ps i ps es = true) : Ends rs a bs i := by
  subst hp
  unfold Ends
  intro s hs
  obtain ⟨e, he⟩ := endsCheck_get h s hs
  exact endCheck_sound hc hg hb he

/-! ## Vollständige Fahnen -/

/-- Zertifikat einer Fahne. `pts` ist die ausgeschriebene Liste
`(combos bs).tail`, damit sie nur einmal berechnet werden muss. `start` ist
die normierte erste Gerade und `rootIdx` die Stelle ihres Vertreters. -/
structure FlagLabel where
  pts : List ℕ
  start : ℕ
  rootIdx : ℕ
  ends : List EndLabel

def flagCheck (rs : Code) (a : Atlas) (cert : ℕ → Option RootLabel)
    (bs : List ℕ) (i : ℕ) (c : FlagLabel) : Bool :=
  ((combos bs).tail == c.pts) &&
    startCheck rs a cert c.pts i c.start c.rootIdx &&
    endsCheck rs a cert c.pts i c.pts c.ends

theorem labelled_of_check {cert : ℕ → Option RootLabel} {cs : List RootLabel}
    (hc : LookupOf cert cs) (hg : RootsGood vs a cs) (hb : Bounded rs)
    {bs : List ℕ} {i : ℕ} {c : FlagLabel}
    (h : flagCheck rs a cert bs i c = true) : Labelled rs vs a bs i := by
  simp only [flagCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hs⟩, he⟩ := h
  exact ⟨startCheck_sound hc hg hp hs, endsCheck_sound hc hg hb hp he⟩

/-- Gemeinsame Prüfung einer Liste von Fahnen mit ihren Nummern. -/
def flagsCheck (rs : Code) (a : Atlas) (cert : ℕ → Option RootLabel) :
    List (List ℕ) → List ℕ → List FlagLabel → Bool
  | [], [], _ => true
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | bs :: bss, i :: js, c :: ds =>
    flagCheck rs a cert bs i c && flagsCheck rs a cert bss js ds

/-- Die Boolesche Prüfung liefert die Voraussetzung für alle Fahnen. -/
theorem forall₂_labelled_of_check {cert : ℕ → Option RootLabel}
    {cs : List RootLabel} (hc : LookupOf cert cs) (hg : RootsGood vs a cs)
    (hb : Bounded rs) {bss : List (List ℕ)} {js : List ℕ} {ds : List FlagLabel}
    (h : flagsCheck rs a cert bss js ds = true) :
    List.Forall₂ (Labelled rs vs a) bss js := by
  induction bss generalizing js ds with
  | nil =>
    cases js with
    | nil => exact List.Forall₂.nil
    | cons j js => simp [flagsCheck] at h
  | cons bs bss ih =>
    cases js with
    | nil => simp [flagsCheck] at h
    | cons j js =>
      cases ds with
      | nil => simp [flagsCheck] at h
      | cons d ds =>
        simp only [flagsCheck, Bool.and_eq_true] at h
        exact List.Forall₂.cons (labelled_of_check hc hg hb h.1) (ih h.2)

end Gruppen2048.PC.Mark.Flag
