module
public import Gruppen2048.ShortMarkStart

/-! Schreierlauf mit voller Trennung der Standardwirkungen und Erzeugern aller verträglichen Paare. -/
set_option Elab.async false
@[expose] public section
namespace Gruppen2048.Fifth.ShortMark
open PC ShortNextForms State Descent
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {Q : Type} [Group Q] {s : Bool} {π : Q →* TopV} {xs : List Q} {rs : Code} {m : ℕ → ℕ → ℕ}
  {l : Raw} {i : ℕ} {O : List ℕ} {cs : List (Option (List ℕ))} {ts : List (Move s × ℕ)}

def Orbit (π : Q →* TopV) (s : Bool) (i : ℕ) (O : List ℕ) : Prop :=
  ∀ t j, Dom t j → (Related (action π s i) (action π t j) ↔ j ∈ O)

def RepPair (xs : List Q) (t : Move s × ℕ) (g : pairs (action π s i) × ℕ) : Prop :=
  holds xs t.1 g.1.val ∧ t.2 = g.2

theorem descend (hm : Full.Rule rs xs m) (hp : PC.Presents rs xs) (hπ : xs.map π = dirs)
    (h1 : series Q 1 = lastGens xs 3) (hl : Initial xs l) (hi : 0 < i) (hd : Dom s i)
    (hr : run (times m) next i (beginMoves s rs.length l) cs = some (O,ts)) :
    Orbit π s i O ∧ ∃ ps : List (pairs (action π s i) × ℕ), List.Forall₂ (RepPair xs) ts ps ∧
        Prim ps ∧ cl (ps.map Prod.fst) = ⊤ := by
  obtain ⟨gs,rg,pg,cg⟩ := start s hm hp hπ h1 hl
  obtain ⟨ds,rd,pd,cd,od,hd'⟩ :=
    run_sound (engine s hm hp hπ h1) i hd _ gs cs O ts rg pg hr
  change cl (ds.map Prod.fst) = stab (cl (gs.map Prod.fst)) (label π s i) at cd
  change ∀ j ∈ O, Dom s j at od
  change ∀ z, (∃ n ∈ O, label π s n = z) ↔ ∃ g ∈ cl (gs.map Prod.fst), g • label π s i = z at hd'
  constructor
  · intro t j hj
    constructor
    · rintro ⟨α,β,h⟩
      obtain rfl := split_type β
      have hβ := fixed_z hπ hi hd.1 hd.2 α β h
      obtain ⟨n,hn,he⟩ := (hd' (label π s j)).mpr ⟨(α,β),(cg _).mpr hβ,(label_iff _ _ _).mpr h⟩
      exact label_inj hπ n j (od _ hn) hj he ▸ hn
    · intro hj'
      have ht := hj.2.symm.trans (od _ hj').2
      subst t
      obtain ⟨g,_,hg⟩ := (hd' (label π s j)).mp ⟨j,hj',rfl⟩
      exact ⟨g.1,g.2,(label_iff g _ _).mp hg⟩
  · have eq : cl (ds.map Prod.fst) = pairs (action π s i) := by
      rw [cd]
      ext g
      change g ∈ cl (gs.map Prod.fst) ∧ g • label π s i = label π s i ↔ _
      rw [cg,label_iff]
      exact ⟨And.right,fun h => ⟨fixed_z hπ hi hd.1 hd.2 g.1 g.2 h,h⟩⟩
    obtain ⟨ps,he,p,c⟩ := restrictP _ _ pd eq
    refine ⟨ps,?_,p,c⟩
    rw [← he,Reps,mapP,List.forall₂_map_right_iff] at rd
    exact rd

#print axioms descend
end Gruppen2048.Fifth.ShortMark
