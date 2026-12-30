module

public import Gruppen2048.Pc4221BaseInit1153
public import Gruppen2048.Pc4221BaseSparse
public import Gruppen2048.Pc422BaseMark1153
public import Gruppen2048.PcSingleShow

set_option Elab.async false

@[expose] public section

namespace Gruppen2048.PC.FourTwoTwoOne

open Mark TwoTwoThree FourTwo FourTwoTwo

set_option maxHeartbeats 320000000
set_option maxRecDepth 32768

private theorem lift9_8957 : liftCode r8_1153 44023446256 = r9_8957 := by decide +kernel

theorem row9_8957 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8957 r9_8957 := by
  have hm : 44023446256 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8957]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8957 : viable r9_8957 (growsLayer 8 1) = opts9_8957 :=
  fastLayer_of_check row9_8957.bound rfl (by decide +kernel) (Sparse.empty [(8, [3, 48, 112, 784, 1792]), (16, [3, 48, 262, 784]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [3, 48, 784])] (by decide +kernel))

theorem ready9_8957 : Ready [4,2,2,1] (growsLayer 8 1) r9_8957 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8957.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8957.bound row9_8957.size row9_8957.proj

private theorem lift9_8958 : liftCode r8_1153 44023446264 = r9_8958 := by decide +kernel

theorem row9_8958 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8958 r9_8958 := by
  have hm : 44023446264 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8958]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8958 : viable r9_8958 (growsLayer 8 1) = opts9_8958 :=
  fastLayer_of_check row9_8958.bound rfl (by decide +kernel) (by decide +kernel)

theorem ready9_8958 : Ready [4,2,2,1] (growsLayer 8 1) r9_8958 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8958.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8958.bound row9_8958.size row9_8958.proj

theorem shows9_8958 : showCheck r8_1153 r9_8958 bs9_8958 [(44023446264, ident 9)] = true :=
  showCheck_single row9_8958 ready8_1153.1 lift9_8958

private theorem lift9_8959 : liftCode r8_1153 44023446265 = r9_8959 := by decide +kernel

theorem row9_8959 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8959 r9_8959 := by
  have hm : 44023446265 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8959]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8959 : viable r9_8959 (growsLayer 8 1) = opts9_8959 :=
  fastLayer_of_check row9_8959.bound rfl (by decide +kernel) (Sparse.empty [(8, [0, 19, 48, 112, 258, 262, 512, 544, 768, 769, 832, 1024, 1026, 1552]), (16, [0, 19, 48, 258, 512, 544, 768, 769, 832, 1024, 1026, 1552, 1792]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [0, 19, 48, 258, 262, 512, 544, 768, 769, 832, 1024, 1026, 1552, 1792])] (by decide +kernel))

theorem ready9_8959 : Ready [4,2,2,1] (growsLayer 8 1) r9_8959 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8959.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8959.bound row9_8959.size row9_8959.proj

private theorem lift9_8960 : liftCode r8_1153 44023446512 = r9_8960 := by decide +kernel

theorem row9_8960 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8960 r9_8960 := by
  have hm : 44023446512 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8960]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8960 : viable r9_8960 (growsLayer 8 1) = opts9_8960 :=
  fastLayer_of_check row9_8960.bound rfl (by decide +kernel) (Sparse.empty [(8, [112, 256, 352]), (16, [256]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [256, 352, 1792])] (by decide +kernel))

theorem ready9_8960 : Ready [4,2,2,1] (growsLayer 8 1) r9_8960 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8960.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8960.bound row9_8960.size row9_8960.proj

private theorem lift9_8961 : liftCode r8_1153 44023446520 = r9_8961 := by decide +kernel

theorem row9_8961 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8961 r9_8961 := by
  have hm : 44023446520 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8961]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8961 : viable r9_8961 (growsLayer 8 1) = opts9_8961 :=
  fastLayer_of_check row9_8961.bound rfl (by decide +kernel) (Sparse.empty [(8, [112, 256, 352]), (16, [256]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [256, 352, 1792])] (by decide +kernel))

theorem ready9_8961 : Ready [4,2,2,1] (growsLayer 8 1) r9_8961 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8961.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8961.bound row9_8961.size row9_8961.proj

private theorem lift9_8962 : liftCode r8_1153 44023446521 = r9_8962 := by decide +kernel

theorem row9_8962 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8962 r9_8962 := by
  have hm : 44023446521 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8962]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8962 : viable r9_8962 (growsLayer 8 1) = opts9_8962 :=
  fastLayer_of_check row9_8962.bound rfl (by decide +kernel) (Sparse.empty [(8, [112, 256, 352]), (16, [256]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [256, 352, 1792])] (by decide +kernel))

theorem ready9_8962 : Ready [4,2,2,1] (growsLayer 8 1) r9_8962 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8962.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8962.bound row9_8962.size row9_8962.proj

private theorem lift9_8963 : liftCode r8_1153 44023446768 = r9_8963 := by decide +kernel

theorem row9_8963 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8963 r9_8963 := by
  have hm : 44023446768 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8963]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8963 : viable r9_8963 (growsLayer 8 1) = opts9_8963 :=
  fastLayer_of_check row9_8963.bound rfl (by decide +kernel) (Sparse.empty [(8, [112, 257, 272, 512, 1792]), (16, [257, 262, 272, 512]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [257, 272, 512])] (by decide +kernel))

theorem ready9_8963 : Ready [4,2,2,1] (growsLayer 8 1) r9_8963 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8963.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8963.bound row9_8963.size row9_8963.proj

private theorem lift9_8964 : liftCode r8_1153 44023446776 = r9_8964 := by decide +kernel

theorem row9_8964 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8964 r9_8964 := by
  have hm : 44023446776 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8964]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8964 : viable r9_8964 (growsLayer 8 1) = opts9_8964 :=
  fastLayer_of_check row9_8964.bound rfl (by decide +kernel) (Sparse.empty [(8, [112, 257, 272, 512, 1792]), (16, [257, 262, 272, 512]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [257, 272, 512])] (by decide +kernel))

theorem ready9_8964 : Ready [4,2,2,1] (growsLayer 8 1) r9_8964 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8964.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8964.bound row9_8964.size row9_8964.proj

private theorem lift9_8965 : liftCode r8_1153 44023446777 = r9_8965 := by decide +kernel

theorem row9_8965 : LayerRow (growsLayer 6 2) 1 r8_1153 bs9_8965 r9_8965 := by
  have hm : 44023446777 ∈ opts8_1153 := by decide +kernel
  rw [← lift9_8965]
  exact layerRow_single ready8_1153.1 (viable8_1153.symm ▸ hm)

theorem viable9_8965 : viable r9_8965 (growsLayer 8 1) = opts9_8965 :=
  fastLayer_of_check row9_8965.bound rfl (by decide +kernel) (Sparse.empty [(8, [112, 257, 272, 512, 1792]), (16, [257, 262, 272, 512]), (23, [592]), (29, [832]), (34, [1072]), (38, [1312]), (41, [1552]), (43, [1792]), (44, [257, 272, 512])] (by decide +kernel))

theorem ready9_8965 : Ready [4,2,2,1] (growsLayer 8 1) r9_8965 := by
  obtain ⟨H,_,hh,xs,hp⟩ := mark8_1153.sound
  obtain ⟨G,_,hg,ys,hq⟩ := row9_8965.sound hp hh (by decide) ready8_1153
  exact layer_ready hp hh hq hg row9_8965.bound row9_8965.size row9_8965.proj

end Gruppen2048.PC.FourTwoTwoOne

