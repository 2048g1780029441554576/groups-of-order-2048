module

public import Gruppen2048.PcFlagLinkStep

/-!
# Verzweigung von Verbindungsproblemen

Ein Rekursionsschritt führt ein Verbindungsproblem auf eine endliche Liste
kleinerer Verbindungsprobleme mit gemeinsamer zweiter Markierung zurück.
Die Zwischenergebnisse `b` und `fs` stehen ausdrücklich im Zertifikat und
werden nur einmal durch `branchCheck` geprüft. Beim Zusammensetzen der
Teilbeweise müssen deshalb keine Verkettungen mehr ausgerechnet werden.
Mit `Links.append` lassen sich lange Listen ausgeglichen zusammensetzen.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark.Flag

/-- Alle Markierungen aus `fs` sind im Sinn von `Link` mit `g` verbunden. -/
def Links (rs : Code) (vs ps : List ℕ) (g : Images) (hs ls : Moves) (rev : Bool)
    (fs : List Images) : Prop := ∀ f ∈ fs, Link rs vs ps f g hs ls rev

/-- Prüfung eines Verzweigungsschritts: `b` ist die normierte erste Markierung,
`fs` enthält der Reihe nach alle normierten zweiten Markierungen, deren Gerade
denselben Vertreter wie `s` besitzt. -/
def branchCheck (rs : Code) (a : Atlas) (ts us : List ℕ)
    (s : ℕ) (f g b : Images) (fs : List Images) : Bool :=
  (rapidCompose rs f (a.state s).norm == b) &&
    ((ts.filter (fun t => us.contains t && (a.state t).root == (a.state s).root)).map
      (fun t => rapidCompose rs g (a.state t).norm) == fs)

variable {rs : Code} {vs ps us qs ts : List ℕ} {f g b : Images} {hs ls ks : Moves}
  {es fs : List Images} {a : Atlas} {s : ℕ} {rev : Bool}

/-- Die leere Liste stellt keine Bedingung. -/
theorem Links.nil : Links rs vs ps g hs ls rev [] := by
  intro k hk
  simp at hk

/-- Eine einzelne Verbindung wird vorne an die Liste angefügt. -/
theorem Links.cons (h : Link rs vs ps f g hs ls rev) (u : Links rs vs ps g hs ls rev fs) :
    Links rs vs ps g hs ls rev (f::fs) := by
  intro k hk
  rcases List.mem_cons.mp hk with hkf | hkt
  · rw [hkf]
    exact h
  · exact u k hkt

/-- Eine einzelne Verbindung als einelementige Liste. -/
theorem Links.singleton (h : Link rs vs ps f g hs ls rev) :
    Links rs vs ps g hs ls rev [f] :=
  Links.cons h Links.nil

/-- Zwei Teillisten werden zusammengesetzt. Damit kann ein Zertifikat als
ausgeglichener Baum statt als lange Kette aufgebaut werden. -/
theorem Links.append (h : Links rs vs ps g hs ls rev es)
    (u : Links rs vs ps g hs ls rev fs) :
    Links rs vs ps g hs ls rev (es ++ fs) := by
  intro k hk
  rcases List.mem_append.mp hk with hke | hkf
  · exact h k hke
  · exact u k hkf

/-- Einschränkung auf eine Teilliste. Reihenfolge und Wiederholungen spielen
keine Rolle, gemeinsame Teilbeweise lassen sich also mehrfach verwenden. -/
theorem Links.mono (h : Links rs vs ps g hs ls rev fs) (hsub : es ⊆ fs) :
    Links rs vs ps g hs ls rev es := by
  intro k hk
  exact h k (hsub hk)

/-- Bedeutung der Prüfung: `b` ist die erste normierte Markierung, und jede
benötigte zweite normierte Markierung kommt in `fs` vor. -/
theorem branchCheck_spec (hc : branchCheck rs a ts us s f g b fs = true) :
    rapidCompose rs f (a.state s).norm = b ∧
      ∀ t ∈ ts, t ∈ us → (a.state t).root = (a.state s).root →
        rapidCompose rs g (a.state t).norm ∈ fs := by
  unfold branchCheck at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hcb, hcf⟩ := hc
  have hbase := eq_of_beq hcb
  have hlist := eq_of_beq hcf
  refine ⟨hbase, ?_⟩
  intro t hts htu hroot
  rw [← hlist]
  refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨hts, ?_⟩, rfl⟩
  simp [htu, hroot]

/-- Verzweigungsschritt: Nach bestandener Prüfung genügt es, die Markierungen
aus `fs` mit `b` zu verbinden. Die Rollen der beiden Markierungen sind dabei
vertauscht, deshalb wird `rev` negiert. -/
theorem Link.branch (hb : Bounded rs) (hf : Shift rs vs ps f qs) (hg : Shift rs vs ps g ts)
    (hu : us ⊆ vs) (hsu : s ∈ us) (hsq : s ∈ qs)
    (h : Chain rs a us hs (fun _ => ks))
    (hc : branchCheck rs a ts us s f g b fs = true)
    (ht : Links rs vs ps b ks ls (!rev) fs) :
    Link rs vs ps f g hs ls rev := by
  obtain ⟨hbase, hmem⟩ := branchCheck_spec hc
  refine Link.reduce hb hf hg hu hsu hsq h ?_
  intro t hts htu hroot
  rw [hbase]
  exact ht _ (hmem t hts htu hroot)

/-- Abschluss eines Zweigs: Gibt es keine Gerade mit passendem Vertreter,
so ist nichts weiter zu zeigen. -/
theorem Link.branch_nil (hb : Bounded rs) (hf : Shift rs vs ps f qs)
    (hg : Shift rs vs ps g ts) (hu : us ⊆ vs) (hsu : s ∈ us) (hsq : s ∈ qs)
    (h : Chain rs a us hs (fun _ => ks))
    (hc : branchCheck rs a ts us s f g b [] = true) :
    Link rs vs ps f g hs ls rev :=
  Link.branch hb hf hg hu hsu hsq h hc Links.nil

end Gruppen2048.PC.Mark.Flag
