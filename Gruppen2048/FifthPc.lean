module

public import Gruppen2048.FifthTail
public import Gruppen2048.PcHom

/-! Anschluss der Relatorwerte an die binären polyzyklischen Präsentationen des Projekts.
Jeder Pc-Code liefert eine endliche Relatorliste, die im Sinne von `Presents` präsentiert.
Damit gelten `class_eq_iff`, `tails_move` und `classes_finite` für jede Gruppe mit Pc-Code. -/

@[expose] public section

set_option Elab.async false

namespace Gruppen2048.Fifth

open Gruppen2048 PC

/-- Relatoren eines Codes, ausgewertet an einer Liste. -/
def relators {G : Type} [Group G] : Code → List G → List G
  | r::rs,x::xs => (x^2 * (PC.word xs r.sq)⁻¹) ::
      (List.zipWith (fun y m => x * y * x⁻¹ * (PC.word xs m)⁻¹) xs r.images ++ relators rs xs)
  | _,_ => []

theorem relators_map {G H : Type} [Group G] [Group H] (f : G →* H) :
    ∀ (rs : Code) (xs : List G), relators rs (xs.map f) = (relators rs xs).map f
  | [],_ => by simp [relators]
  | _::_,[] => by simp [relators]
  | r::rs,x::xs => by
    simp only [List.map_cons,relators,List.map_append,relators_map f rs xs,PC.word_map,map_mul,
      map_pow,map_inv,List.zipWith_map_left,List.map_zipWith]

theorem zip_iff {G : Type} [Group G] (x : G) (w : ℕ → G) : ∀ (xs : List G) (ms : List ℕ),
    ms.length = xs.length →
    (xs.map (fun y => x * y * x⁻¹) = ms.map w ↔
      ∀ z ∈ List.zipWith (fun y m => x * y * x⁻¹ * (w m)⁻¹) xs ms, z = 1)
  | [],[],_ => by simp
  | y::ys,m::ms,h => by
    simp only [List.map_cons,List.cons.injEq,List.zipWith_cons_cons,List.mem_cons,
      forall_eq_or_imp,mul_inv_eq_one]
    exact and_congr Iff.rfl (by
      simpa only [mul_inv_eq_one] using zip_iff x w ys ms (Nat.succ.inj h))

theorem relations_iff {G : Type} [Group G] : ∀ (rs : Code) (xs : List G), Bounded rs →
    xs.length = rs.length → (Relations rs xs ↔ ∀ w ∈ relators rs xs, w = 1)
  | [],[],_,_ => by simp [Relations,relators]
  | r::rs,x::xs,hb,hl => by
    have hl' : xs.length = rs.length := Nat.succ.inj hl
    have h1 := relations_iff rs xs hb.1 hl'
    have h2 := zip_iff x (PC.word xs) xs r.images (hb.2.1.trans hl'.symm)
    simp only [Relations,relators,List.mem_cons,List.mem_append]
    rw [h1,h2]
    constructor
    · rintro ⟨h3,h4,h5⟩ w (rfl | hw | hw)
      · rw [h4,mul_inv_cancel]
      · exact h5 w hw
      · exact h3 w hw
    · intro h
      exact ⟨fun w hw => h w (.inr (.inr hw)),mul_inv_eq_one.mp (h _ (.inl rfl)),
        fun w hw => h w (.inr (.inl hw))⟩

/-- Freie Erzeuger zu einer Liste. -/
def frees {G : Type} (xs : List G) : List (FreeGroup (Fin xs.length)) :=
  List.ofFn FreeGroup.of

theorem frees_map {G H : Type} [Group H] (xs : List G) (c : Fin xs.length → H) :
    (frees xs).map (FreeGroup.lift c) = List.ofFn c := by
  rw [frees,List.map_ofFn]
  congr 1
  funext i
  simp

/-- Jeder Pc-Code präsentiert im Sinne der Relatorwerte. -/
theorem presents_of_pc {G : Type} [Group G] {rs : Code} {xs : List G} (hb : Bounded rs)
    (hp : PC.Presents rs xs) :
    Presents xs.get (relators rs (frees xs)).get := by
  have hlen : xs.length = rs.length := Relations.length hp.rels
  have hxs : (frees xs).map (FreeGroup.lift xs.get) = xs := by
    rw [frees_map]; exact List.ofFn_get xs
  refine ⟨?_,?_⟩
  · intro g
    obtain ⟨n,rfl⟩ := hp.exists_word_eq g
    exact ⟨PC.word (frees xs) n,by rw [← PC.word_map,hxs]⟩
  · apply le_antisymm
    · let N := Subgroup.normalClosure (Set.range (relators rs (frees xs)).get)
      let π := QuotientGroup.mk' N
      have hr : Relations rs ((frees xs).map π) := by
        rw [relations_iff rs _ hb (by simp [frees,hlen]),relators_map]
        intro w hw
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
        refine (QuotientGroup.eq_one_iff v).mpr (Subgroup.subset_normalClosure ?_)
        obtain ⟨i,hi⟩ := List.get_of_mem hv
        exact ⟨i,hi⟩
      have hc : (hp.lift hr).comp (FreeGroup.lift xs.get) = π := by
        ext i
        have h1 := hp.map_lift hr
        have h2 := congrArg (fun l => l[i.val]?) h1
        simpa [frees] using h2
      intro w hw
      have h1 := DFunLike.congr_fun hc w
      rw [MonoidHom.comp_apply,MonoidHom.mem_ker.mp hw,map_one] at h1
      exact (QuotientGroup.eq_one_iff w).mp h1.symm
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i,rfl⟩
      have h1 := (relations_iff rs xs hb hlen).mp hp.rels
      refine h1 _ ?_
      have h2 := relators_map (FreeGroup.lift xs.get) rs (frees xs)
      rw [hxs] at h2
      rw [h2]
      exact List.mem_map_of_mem (List.get_mem _ i)

variable {Q A : Type} [Group Q] [AddCommGroup A] {φ : Q →* AddAut A}

/-- Eine Erweiterung ist trivial, wenn sich die Erzeuger so heben lassen,
dass alle Zeilen des Codes gelten. -/
theorem edge_of_relations {rs : Code} {xs : List Q} (hp : PC.Presents rs xs)
    (f : cocycles φ) :
    (∃ ys : List (Ext f), ys.map (Ext.proj f) = xs ∧ Relations rs ys) → f ∈ edges φ := by
  rintro ⟨ys,hy,hr⟩
  refine edge_of_split f (hp.lift hr) fun x => ?_
  have : (Ext.proj f).comp (hp.lift hr) = MonoidHom.id Q := by
    apply hp.hom_ext_map
    have h1 : xs.map ((Ext.proj f).comp (hp.lift hr)) = (xs.map (hp.lift hr)).map (Ext.proj f) := by
      rw [List.map_map]; rfl
    rw [h1,hp.map_lift hr,hy]
    exact (List.map_id xs).symm
  exact DFunLike.congr_fun this x

/-- Für Gruppen mit Pc-Code entscheiden die endlich vielen Relatorwerte über die Klasse. -/
theorem class_eq_pc {rs : Code} {xs : List Q} (hb : Bounded rs) (hp : PC.Presents rs xs)
    (f g : cocycles φ) :
    (QuotientAddGroup.mk f : Classes φ) = QuotientAddGroup.mk g ↔
      ∃ e ∈ edges φ, tails xs.get (relators rs (frees xs)).get g =
        tails xs.get (relators rs (frees xs)).get f +
          tails xs.get (relators rs (frees xs)).get e :=
  class_eq_iff _ _ (presents_of_pc hb hp) f g

end Gruppen2048.Fifth
