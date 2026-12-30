module

public import Gruppen2048.PcMarkWords
public import Gruppen2048.PcMarkProject
public import Gruppen2048.PcMarkUnique
public import Gruppen2048.PcMarkDelta
public import Gruppen2048.PcMarkModify

/-!
# Erzeugerwechsel bei zentralen Erweiterungen

Die Liste der Bahnpunkte enthält je eine normierte Präsentation mit einer
ausgezeichneten Projektion auf die Elterngruppe. Für jeden Wechsel der
Elternerzeuger liefert das Zertifikat einen neuen Bahnpunkt und eine Folge
von Automorphismen der Erweiterung. Dadurch genügt die Prüfung an Erzeugern
der Automorphismengruppe des Elternteils.
-/

@[expose] public section

namespace Gruppen2048.PC.Mark

structure Change where
  img : Images
  pre : Images

structure Point where
  tag : ℕ
  img : Images
  pre : Images

def fixLast (rs : Code) (a : Images) := a ++ [2 ^ rs.length]

def Change.valid (rs : Code) (b : ℕ) (g : Change) : Bool :=
  let t := liftCode rs b
  let a := fixLast rs g.img
  isMap t t a && covers t a g.pre

def Point.valid (rs : Code) (b : ℕ) (s : Point) : Bool :=
  let a := fixLast rs s.img
  let t := liftCode rs b
  (normalBits rs).contains s.tag && isMap (liftCode rs s.tag) t a && covers t a s.pre &&
    (s.tag != b || s.img == ident rs.length)

def moves (rs : Code) (d : ℕ) (cs : List Change) : Moves :=
  cs.map (fun g => fixLast rs g.img) ++
    (List.range (2 ^ d)).map (kernelMove rs.length)

/-- Der Weg wird vom Ziel her ausgewertet. -/
def path (rs : Code) (cs : List Change) : List ℕ → Images → Images
  | [], t => t.map (· % 2 ^ rs.length)
  | i :: is, t => match cs[i]? with
    | none => path rs cs is t
    | some g => compose rs g.img (path rs cs is t)

variable {G H : Type} [Group G] [Group H] {rs : Code} {xs ys ws : List G}
  {z : G} {b d : ℕ} {cs : List Change} {s : Point}

theorem fixLast_eq (h : Presents (liftCode rs b) (ys ++ [z])) (a : Images) :
    substW (ys ++ [z]) (fixLast rs a) = substW (ys ++ [z]) a ++ [z] := by
  have he : rs.length = ys.length := by simpa using h.rels.length.symm
  rw [fixLast, he, substW, List.map_append, List.map_singleton, Extension.append_last]
  rfl

theorem Change.sound {g : Change} (hv : g.valid rs b = true)
    (h : Presents (liftCode rs b) (ys ++ [z])) :
    Presents (liftCode rs b) (substW (ys ++ [z]) g.img ++ [z]) := by
  rw [← fixLast_eq h]
  simp only [valid,Bool.and_eq_true] at hv
  exact presents_substW h rfl hv.1 hv.2

theorem Point.sound (hv : s.valid rs b = true) (h : Presents (liftCode rs b) (ys ++ [z])) :
    s.tag ∈ normalBits rs ∧ Presents (liftCode rs s.tag) (substW (ys ++ [z]) s.img ++ [z]) ∧
      (s.tag = b → s.img = ident rs.length) := by
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at hv
  rw [← fixLast_eq h]
  exact ⟨hv.1.1.1,presents_substW h (by simp) hv.1.1.2 hv.1.2,fun e => hv.2.resolve_left (not_not.mpr e)⟩

theorem path_sound (hc : ∀ g ∈ cs, g.valid rs b = true)
    (π : G →* H) (hz : π z = 1) (is : List ℕ) (t : Images)
    (hproj : ∀ {us : List G}, Presents (liftCode rs b) (us ++ [z]) → Presents rs (us.map π))
    (h : Presents (liftCode rs b) (ys ++ [z])) :
    ∃ vs : List G, Presents (liftCode rs b) (vs ++ [z]) ∧
      Reach (moves rs d cs) (ys ++ [z]) (vs ++ [z]) ∧
      substW (ys.map π) (path rs cs is t) = substW (vs.map π) t := by
  induction is generalizing ys with
  | nil =>
    refine ⟨ys,h,.refl,?_⟩
    rw [path,substW,List.map_map]
    exact List.map_congr_left (fun i _ => (hproj h).rels.word_mod_code i)
  | cons i is ih =>
    rw [path]
    cases he : cs[i]? with
    | none => exact ih h
    | some g =>
      have hm := List.mem_of_getElem? he
      have hg := Change.sound (hc _ hm) h
      let us := substW (ys ++ [z]) g.img
      have hu : us.map π = substW (ys.map π) g.img := substW_drop π hz _
      have hR : Reach (moves rs d cs) (ys ++ [z]) (us ++ [z]) := by
        rw [show us ++ [z] = _ from (fixLast_eq h g.img).symm]
        exact .single (List.mem_append_left _ (List.mem_map.mpr ⟨g,hm,rfl⟩))
      obtain ⟨vs,hv,hr,heq⟩ := ih hg
      refine ⟨vs,hv,hR.trans hr,?_⟩
      simp only [← substW_comp (hproj h).rels, ← hu]
      exact heq

abbrev Edge := ℕ × List ℕ

structure Orbit where
  autos : List Change
  table : List (Point × List Edge)

def Orbit.points (o : Orbit) : List Point := o.table.map Prod.fst

def Orbit.edge (o : Orbit) (rs : Code) (s : Point) (g : Images) (e : Edge) : Bool :=
  match o.points[e.1]? with
  | none => false
  | some t => compose rs s.img g == path rs o.autos e.2 t.img

def Orbit.edges (o : Orbit) (rs : Code) (s : Point) : Moves → List Edge → Bool
  | [], _ => true
  | _::_, [] => false
  | g::gs, e::es => o.edge rs s g e && o.edges rs s gs es

def Orbit.check (o : Orbit) (rs : Code) (gs : Moves) (b : ℕ) : Bool :=
  o.autos.all (Change.valid rs b) &&
  o.points.any (fun s => s.img == ident rs.length) &&
  o.table.all (fun r => r.1.valid rs b && o.edges rs r.1 gs r.2)

variable {o : Orbit} {gs : Moves} {p : List ℕ}

theorem Orbit.edges_sound {es : List Edge} {g : Images}
    (h : o.edges rs s gs es = true) (hg : g ∈ gs) :
    ∃ t ∈ o.points, ∃ is : List ℕ, compose rs s.img g = path rs o.autos is t.img := by
  induction gs generalizing es with
  | nil => contradiction
  | cons a gs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [edges,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hg with rfl | hm
      · have hh := h.1
        rw [edge] at hh
        split at hh
        · contradiction
        next t he => exact ⟨t,List.mem_of_getElem? he,e.2,beq_iff_eq.mp hh⟩
      · exact ih h.2 hm

theorem Orbit.row (h : o.check rs gs b = true) (hs : s ∈ o.points) :
    s.valid rs b = true ∧ ∃ es, o.edges rs s gs es = true := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨t,es⟩,ht,rfl⟩ := List.mem_map.mp hs
  exact ⟨(h.2 _ ht).1,es,(h.2 _ ht).2⟩

theorem Orbit.transport (h : o.check rs gs b = true) (π : G →* H) (hz : π z = 1)
    (hproj : ∀ {us : List G}, Presents (liftCode rs b) (us ++ [z]) → Presents rs (us.map π))
    (h0 : Presents (liftCode rs b) (ys ++ [z])) {as : List H} (hr : Reach gs (ys.map π) as) :
    ∃ s ∈ o.points, ∃ us : List G, Presents (liftCode rs b) (us ++ [z]) ∧
      Reach (moves rs d o.autos) (ys ++ [z]) (us ++ [z]) ∧ as = substW (us.map π) s.img := by
  have hh := h
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at hh
  induction hr with
  | refl =>
    obtain ⟨s,hs,he⟩ := hh.1.2
    exact ⟨s,hs,ys,h0,.refl,by rw [he,substW_ident (hproj h0).rels]⟩
  | @step as g _ hg ih =>
    obtain ⟨s,hs,us,hu,hr,rfl⟩ := ih
    obtain ⟨es,he⟩ := (row h hs).2
    obtain ⟨t,ht,is,heq⟩ := edges_sound he hg
    obtain ⟨vs,hv,hr',hh'⟩ := path_sound (d := d) hh.1.1 π hz is t.img hproj hu
    exact ⟨t,ht,vs,hv,hr.trans hr',by rw [substW_comp (hproj hu).rels,heq,hh']⟩

/-- Jede andere normierte Präsentation derselben Gruppe wird von der
Tabelle erreicht. Bei gleichem Code genügen die Erzeuger der Tabelle
und die Änderungen der Hebungen im Kern. -/
theorem Orbit.classify (h : o.check rs gs b = true) (hfull : Full rs gs)
    (ht : deltaCheck rs d = true) (hb : Bounded rs) (hh : HasShape H p) (hc : HasCode H rs)
    (hg : HasShape G (p ++ [1])) (h0 : Presents (liftCode rs b) (ys ++ [z]))
    {a : ℕ} (hn : a ∈ normalBits rs) {u : G} (hq : Presents (liftCode rs a) (ws ++ [u])) :
    (∃ s ∈ o.points, s.tag = a) ∧
      (a = b → Reach (moves rs d o.autos) (ys ++ [z]) (ws ++ [u])) := by
  obtain ⟨xs,hp⟩ := hc
  have : Finite G := h0.finite
  obtain ⟨π,hπ,hm,hz,hz',hk⟩ := hp.project h0 hb (liftCode_ok rs b)
  have hz1 := (hk z).mpr (Or.inr rfl)
  obtain ⟨rfl,hp'⟩ := hp.project_mark hq hb hg hh π hπ hz hk
  have hproj {vs : List G} (hv : Presents (liftCode rs b) (vs ++ [u])) :
      Presents rs (vs.map π) := (hp.project_mark hv hb hg hh π hπ hz hk).2
  obtain ⟨s,hs,us,hu,hr,he⟩ :=
    transport (d := d) h π hz1 hproj h0 (hfull (hproj h0) hp')
  obtain ⟨hsn,hsv,hsi⟩ := Point.sound (row h hs).1 hu
  have he' : (substW (us ++ [u]) s.img).map π = ws.map π :=
    (substW_drop π hz1 _).trans he.symm
  have htag := (hsv.mark_unique hq hb hsn hn π hz hz' hk he').1
  refine ⟨⟨s,hs,htag⟩,?_⟩
  intro e
  rw [hsi (htag.trans e), substW_ident (hproj hu).rels] at he
  obtain ⟨_,c,hcl,hcd,hw⟩ := hu.mark_unique hq hb
    ((htag.trans e) ▸ hsn) hn π hz hz' hk he.symm
  have hlen : us.length = rs.length := by simpa using hu.rels.length
  have hmem : kernelMove rs.length c ∈ moves rs d o.autos :=
    List.mem_append_right _ (List.mem_map.mpr
      ⟨c,List.mem_range.mpr (deltaCheck_lt ht hcl hcd),rfl⟩)
  have hr' := hr.step hmem
  rw [substW, ← hlen, kernelMove_eq] at hr'
  rw [hw]
  exact hr'

theorem Orbit.full (h : o.check rs gs b = true) (hfull : Full rs gs)
    (ht : deltaCheck rs d = true) (hb : Bounded rs) (hh : HasShape H p) (hc : HasCode H rs)
    (hn : b ∈ normalBits rs)
    (shape : ∀ {K : Type} [Group K], HasCode K (liftCode rs b) → HasShape K (p ++ [1])) :
    Full (liftCode rs b) (moves rs d o.autos) := by
  intro G inst xs ys hp hq
  have hg := shape (K := G) ⟨xs,hp⟩
  have hn1 : xs ≠ [] := by intro he; have hl := hp.rels.length; simp [he] at hl
  have hn2 : ys ≠ [] := by intro he; have hl := hq.rels.length; simp [he] at hl
  obtain ⟨vs,z,rfl⟩ := exists_eq_append_singleton xs hn1
  obtain ⟨ws,u,rfl⟩ := exists_eq_append_singleton ys hn2
  exact (classify h hfull ht hb hh hc hg hp hn hq).2 rfl

end Gruppen2048.PC.Mark
