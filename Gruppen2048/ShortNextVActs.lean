module

public import Gruppen2048.PcNonemptyCombos
public import Gruppen2048.PcSquareApart
public import Gruppen2048.ShortNextJoin
public import Gruppen2048.ShortNextVInit
public import Gruppen2048.ShortNextVLookup
public import Gruppen2048.ShortNextVPivots

set_option Elab.async false

@[expose] public section
namespace Gruppen2048.PC.ShortNextV
open Mark TwoTwoThree Mark.Slope
set_option maxHeartbeats 320000000
set_option maxRecDepth 65536

private theorem axisIn {vs : List ℕ} {a : ℕ} (h : a ∈ vs) : a ∈ combos vs := by
  induction vs with
  | nil => contradiction
  | cons b vs ih =>
    rw [combos_cons_eq_append]
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨ys,hy⟩ := exists_combos_eq_zero_cons vs
      exact List.mem_append_right _ (List.mem_map.mpr ⟨0,by rw [hy]; simp,by simp⟩)
    · exact List.mem_append_left _ (ih h)

private theorem fullAction {g pre ws : Images} {qs : List LinePair}
    (hg : quickMap shortElem5 shortElem5 g pre = true)
    (hm : packedCheck shortElem5 g ws qs = true)
    (ht : qs.all (fun q => (reducedAxes shortElem5).contains q.1) = true) :
    LineAction shortElem5 g (pairSums qs) := by
  obtain ⟨H,_,xs,hp⟩ := shortElem5_realizes
  obtain ⟨him,hcov⟩ := quickMap_sound shortElem5_realizes shortElem5_bounded hg
  have hq := presents_substW hp rfl him hcov
  simp only [reducedAxes_eq, List.all_eq_true, List.contains_iff_mem] at ht
  apply lineAction_of_pairModels hp
  apply pairSums_models hp hq shortElem5_bounded
  intro q h
  apply packedCheck_models hp hq shortElem5_bounded hm q h
  rw [Plane.normalCols_eq shortElem5_realizes shortElem5_bounded]
  exact axisIn (ht q h)

def cols0_0 : List LinePair := [(1, 16384), (2, 16), (4, 256), (8, 2048), (16, 8192)]
def cols0_1 : List LinePair := [(32, 1), (64, 2), (128, 4), (256, 8), (512, 32)]
def cols0_2 : List LinePair := [(1024, 64), (2048, 128), (4096, 512), (8192, 1024), (16384, 4096)]

def cols0 := cols0_0 ++ (cols0_1 ++ cols0_2)
def car0 : Journey.Action := tab 2562364213465068525726146679988711599635390529728803967464233626691060251311589244460064836562891446108084455340385993773639114809785175316103168 4477739390049101851735841072064977103015373633174182438277113668621897353551032884353418057247821122266822984194404044619927675087743172509696 554858774367172003141283054832665526429045252362580231001335619246325615122928784106521951589218531747643601057732787079668878676120469445279744

theorem verified0 : Journey.Verified car0 (pairSums cols0) :=
  tab_sound (xs := cols0_0) (ys := cols0_1) (zs := cols0_2)
    (a := 2562364213465068525726146679988711599635390529728803967464233626691060251311589244460064836562891446108084455340385993773639114809785175316103168) (b := 4477739390049101851735841072064977103015373633174182438277113668621897353551032884353418057247821122266822984194404044619927675087743172509696) (c := 554858774367172003141283054832665526429045252362580231001335619246325615122928784106521951589218531747643601057732787079668878676120469445279744)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem checkedG0 : quickMap shortElem5 shortElem5 [2, 4, 8, 16, 1] [16, 1, 2, 4, 8] = true :=
  by decide +kernel

theorem act0 : LineAction shortElem5 [2, 4, 8, 16, 1] (pairSums cols0) :=
  fullAction (ws := [17179869216, 16777280, 268435584, 2147483904, 8589935104, 1049600, 2099200, 4198400, 8396800, 33570816, 67141632, 134283264, 537001984, 1074003968, 4295491584]) checkedG0 (by decide +kernel) (by decide +kernel)

def cols1_0 : List LinePair := [(1, 1), (2, 3), (4, 4), (8, 8), (16, 16)]
def cols1_1 : List LinePair := [(32, 33), (64, 68), (128, 136), (256, 272), (512, 512)]
def cols1_2 : List LinePair := [(1024, 1024), (2048, 2048), (4096, 4096), (8192, 8192), (16384, 16384)]

def cols1 := cols1_0 ++ (cols1_1 ++ cols1_2)
def car1 : Journey.Action := tab 2858136288701139539476422013456156749174848531836956445080432422861071872378612336433032086835998238528115047822200207502901583034492349612032 97271710132758378245500268198477326285846917876566246536896896094205541637835303567189252568760981803801360839051777023840188834639522374385664 3024283224695926930933319946935097582773761095520273173689089155526756465283457062880489697949278024327096437765946235019188805476406726339067904

theorem verified1 : Journey.Verified car1 (pairSums cols1) :=
  tab_sound (xs := cols1_0) (ys := cols1_1) (zs := cols1_2)
    (a := 2858136288701139539476422013456156749174848531836956445080432422861071872378612336433032086835998238528115047822200207502901583034492349612032) (b := 97271710132758378245500268198477326285846917876566246536896896094205541637835303567189252568760981803801360839051777023840188834639522374385664) (c := 3024283224695926930933319946935097582773761095520273173689089155526756465283457062880489697949278024327096437765946235019188805476406726339067904)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem checkedG1 : quickMap shortElem5 shortElem5 [3, 2, 4, 8, 16] [3, 2, 4, 8, 16] = true :=
  by decide +kernel

theorem act1 : LineAction shortElem5 [3, 2, 4, 8, 16] (pairSums cols1) :=
  fullAction (ws := [1048608, 3145792, 4194432, 8388864, 16777728, 34604032, 71305216, 142610432, 285220864, 536887296, 1073774592, 2147549184, 4295098368, 8590196736, 17180393472]) checkedG1 (by decide +kernel) (by decide +kernel)

def small5 : LineTable := [pairSums cols0,pairSums cols1]
def rides5 : List Journey.Action := [car0,car1]

theorem good5 : GoodActions shortElem5 small5 :=
  GoodActions.cons checkedG0 act0 (GoodActions.cons checkedG1 act1 (GoodActions.nil _))

theorem rides5_ok : Journey.Acts rides5 small5 :=
  Journey.Acts.cons (List.mem_cons_self) verified0
    (Journey.Acts.cons (List.mem_cons_of_mem _ List.mem_cons_self) verified1 Journey.Acts.nil)

#print axioms good5
#print axioms rides5_ok

end Gruppen2048.PC.ShortNextV
