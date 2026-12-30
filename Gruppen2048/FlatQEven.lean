module

public import Gruppen2048.FlatQFirst

@[expose] public section

namespace Gruppen2048.Flat.Mask

set_option maxHeartbeats 80000000
set_option maxRecDepth 8192
set_option Elab.async false

def gensE0 : List Word := shearGroup 4 1 ++ []

abbrev cellE0 := Orbits 10 gensE0

private def repsE0 : List ℕ := [0, 1, 2, 4, 6, 7, 12, 16, 17, 52, 53, 80, 116, 160, 168, 169]
private def inksE0 : List ℕ := [0x2b8e8e2bbde7e7bd8e178e17dbbddbbd8e8eb2b27e7ebdbd2b17b271e7db7ebda50faaffffaa0fa50f9996ff96ff0f99aa96820096aa0082ffff0033ffff0033bddb7ee7e77edbbde7bd7edb7edbe7bde7dbbd7edbe77ebdbdbdbdbdbdbdbdbdff9696ff69ffff69aaffaaffff55ff550f0f0000ffff0000a5998233695500b2,
  0x1c43431ccd3737cd432c432c3bcd3bcd4343c1c17373cdcd1c2cc1c2ecdccecd550fff0000ff0f550f69ff00ff000f69ffff3cffffffff3c0000ffff0000ffffcd3b73ecec733bcd37cd73dc73dc37cd373bcdce3b37cecdcdcdcdcdcdcdcdcd00ffff0069ffff69ff00ff00ff55ff550f0fffffffffffff55693cff6955ff3c,
  0xcf3f3fcff1f4f4f13fcf3fcff8f1f8f13f3ffcfc4f4ff1f1cfcffcfc2f1ff2f105f0fffffffff005f009fffffffff009ffffffffffffffffffffffccffffffccf1f84f2f2f4ff8f1f4f14f1f4f1ff4f1f4f8f1f2f8f4f2f1f1f1f1f1f1f1f1f1ffffffff69000069ffffffff00550055f0f0ffff0000f0f00509ffcc6955f0c0,
  0xfffffffffefbfbfefffffffff7fef7feffffffffbfbffefeffffffffdfeffdfefafffffffffffffafff6fffffffffff6ffff0000ffff0000ffff0000ffff0000fef7bfdfdfbff7fefbfebfefbfeffbfefbf7fefdf7fbfdfefefefefefefefefeffffffff96ffff96ffffffffffaaffaaffff0000ffff0000faf6000096aa0000]

theorem countE0 : Nat.card cellE0 = 16 :=
  (count (m := 10) (gs := gensE0) (reps := repsE0) (cs := inksE0) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE1 : List Word := shearGroup 4 1 ++ [[(0, 10)]]

abbrev cellE1 := Orbits 10 gensE1

private def repsE1 : List ℕ := [0, 2, 4, 6, 12, 16, 52, 80, 116, 160, 168]
private def inksE1 : List ℕ := [0x030c0c033fcfcf3f0c030c03cf3fcf3f0c0c3030fcfc3f3f03033030f3f33f3f0f0f00ffff000f0f0f0f00ff00ff0f0f0000c300000000c3ffff0000ffff00003fcffcf3f3fccf3fcf3ffcf3fcf3cf3fcfcf3f3fcfcf3f3f3f3f3f3f3f3f3f3fff0000ffffffffff00ff00ffffffffff0f0f0000ffff0f0f0f0fc300ffff0fcc,
  0x3cc3c33ccc3333ccc33cc33c33cc33ccc3c3c3c33333cccc3c3cc3c3ccccccccf00fff0000ff0ff00ff0ff00ff000ff0ffffc300ffff00c30000003300000033cc3333cccc3333cc33cc33cc33cc33cc3333cccc3333cccccccccccccccccccc00ffff0000ffff00ff00ff00ff00ff000f0f0000ffff0000f0f0c333000000f0,
  0x30c0c0300f0f0f0fc030c0300f0f0f0fc0c00303f0f00f0f30300303f0f00f0fff0f000000000fff0fff000000000fff00003cff0000ff3c0000ffcc0000ffcc0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ffffffff00000000ffffffff0f0ffffffffff0f0ffff3cccfffff000,
  0xcf3f3fcff0f0f0f03fcf3fcff0f0f0f03f3ffcfc0f0ff0f0cfcffcfc0f0ff0f000f0fffffffff000f000fffffffff000ffff0000ffff0000ffff0000ffff0000f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000f0f00000000000000000000000000000]

theorem countE1 : Nat.card cellE1 = 11 :=
  (count (m := 10) (gs := gensE1) (reps := repsE1) (cs := inksE1) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE2 : List Word := shearGroup 4 2 ++ []

abbrev cellE2 := Orbits 10 gensE2

private def repsE2 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16, 17, 24, 25, 32, 34, 40, 41, 42, 43, 48, 49, 52, 53, 56, 57, 60, 61, 80, 96, 112, 116, 160, 168, 169, 224, 232, 233, 256, 257, 258, 259, 260, 261, 262, 263, 800, 801, 802, 803, 804, 805, 806, 807]
private def inksE2 : List ℕ := [0x55555555aaaaaaaa55aa55aa55aa55aa55555555aaaaaaaa55aa55aa55aa55aaaaf055ffff55f0aaf06696009600f0665596aaff9655ffaaff00ffccff00ffccaa55aa5555aa55aaaaaaaaaaaaaaaaaaaa55aa5555aa55aaaaaaaaaaaaaaaaaaff9696ff960000965500550000aa00aaf0f0ffff0000f0f0aa66aacc96aaf0aa,
  0x33cccc3333cccc33cc33cc33cc33cc33cccc3333cccc33333333333333333333f0ffaaffffaafff0fff000000000fff0aa003c0000aa003cff0000ffff0000ff33cccc3333cccc33cc33cc33cc33cc33cccc3333cccc33333333333333333333ff0000ff00000000aa00aa0000ff00ffffff000000000000f0f03cff00ff00cc,
  0x3cc3c33cc33c3cc3c33cc33c3cc33cc3c3c3c3c3c3c3c3c33c3cc3c33c3cc3c300ff00000000ff00ffffff00ff00ffff00ff00ffff00ff000000ffff0000ffffc33cc33c3cc33cc33cc3c33cc33c3cc33c3cc3c33c3cc3c3c3c3c3c3c3c3c3c300ffff00ffffffff00000000ff00ff00ffffffffffff000000ff00ffff0000f0,
  0x30c0c030fcf3f3fcc030c030f3fcf3fcc0c003033f3ffcfc30300303cfcffcfcffff00000000ffffff0000000000ff00000000ff0000ff000000ffff0000fffffcf33fcfcf3ff3fcf3fc3fcf3fcff3fcf3f3fcfcf3f3fcfcfcfcfcfcfcfcfcfc00000000ffffffff00000000ffffffffffffffffffffffffff0000ffffffff00,
  0xcf3f3fcf000000003fcf3fcf000000003f3ffcfc00000000cfcffcfc00000000ffff00000000ffffffff00000000ffff0000ffff0000ffff0000ff000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000ff00ff00ffffffffffff0000ffffff0000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffff00000000ffffffff0000ffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff0000000000000000000000000000000000000000]

theorem countE2 : Nat.card cellE2 = 54 :=
  (count (m := 10) (gs := gensE2) (reps := repsE2) (cs := inksE2) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE3 : List Word := shearGroup 4 2 ++ [[(2, 10)]]

abbrev cellE3 := Orbits 10 gensE3

private def repsE3 : List ℕ := [0, 1, 2, 3, 8, 16, 17, 24, 32, 34, 40, 41, 48, 49, 56, 57, 80, 96, 112, 160, 168, 169, 224, 232, 256, 257, 258, 259, 800, 801, 802, 803]
private def inksE3 : List ℕ := [0x55555555aaaaaaaa55aa55aa55aa55aa55555555aaaaaaaa55aa55aa55aa55aaaa00aa0000aa00aa0066ffffffff0066aaffaaffffaaffaa00ffffcc00ffffccaa55aa5555aa55aaaaaaaaaaaaaaaaaaaa55aa5555aa55aaaaaaaaaaaaaaaaaa00ffff00ff0000ffaaffaaff005500550000ffff00000000aa66aaccff5500aa,
  0xcc3333cccc3333cc33cc33cc33cc33cc3333cccc3333ccccccccccccccccccccffff00ffff00ffffff00ffffffffff0000ffff00ff0000ffffff0000ffff0000cc3333cccc3333cc33cc33cc33cc33cc3333cccc3333ccccccccccccccccccccffffffffff0000ff00ff00ff00aa00aaffff000000000000ff00ff00ffaa00cc,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ff00ffffffff00ff00ffff00ff0000ffffff0000ffff0000ff000000ff0000000000000000000000000000000000000000000000000000000000000000000000ffffffffff0000ffff00ff0000ff00ff000000000000ffffffff0000ffffff00,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000ff00ff0000000000ff0000ff00000000ff000000ff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffff00000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffffffffffff00ff00ffffffffff00ffff00ffffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ffffffffff00ff00ffffffffffff00000000000000000000]

theorem countE3 : Nat.card cellE3 = 32 :=
  (count (m := 10) (gs := gensE3) (reps := repsE3) (cs := inksE3) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE4 : List Word := shearGroup 4 2 ++ [[(2, 0), (2, 1), (4, 3), (7, 6)]]

abbrev cellE4 := Orbits 10 gensE4

private def repsE4 : List ℕ := [0, 1, 2, 3, 4, 7, 8, 12, 16, 17, 32, 34, 40, 41, 42, 43, 48, 49, 52, 80, 96, 112, 116, 160, 168, 169, 256, 257, 258, 259, 260, 263, 800, 801, 802, 803, 804, 807]
private def inksE4 : List ℕ := [0x55555555aaaaaaaa55aa55aa55aa55aa55555555aaaaaaaa55aa55aa55aa55aaaa0faa0000aa0faa0f6669ff69ff0f66aa69aa0069aa00aa00ff00cc00ff00ccaa55aa5555aa55aaaaaaaaaaaaaaaaaaaa55aa5555aa55aaaaaaaaaaaaaaaaaa0069690096ffff96aaffaaffffaaffaa0f0f0000fffff0f0aa66aacc96aaf0aa,
  0xc83232c8b3ececb332c432c4dcb3dcb332328c8cceceb3b3c8c48c4c373b73b35af000000000f05af09096ff96fff09000963c009600003c00ff00ff00ff00ffb3dcce3737cedcb3ecb3ce3bce3becb3ecdcb373dcec73b3b3b3b3b3b3b3b3b300969600ffffffff00ff00ffff00ff00f0f00000ffffffff5a903cffff00ff4c,
  0x06090906dc7373dc09090909b3dcb3dc090960603737dcdc06096090cecdecdcffff00ffff00ffffff00ffffffffff0000ffffffff00ffffffffff00ffffff00dcb337cece37b3dc73dc37cd37cd73dc73b3dcecb373ecdcdcdcdcdcdcdcdcdcffffffffff0000ff00ff00ff00000000ffffffff0000ffffff00ff00ff00ff90,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffffff00ff0000ff00ff0000000000000000ff00ff0000ff00ff000000ff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ff00ff0000ff00ff0000000000000000ff00ffff00ff0000,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00ffffffffffff00ffffffffffffffffffff00ffffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ffffffffff00ff00ffffffffffff000000ff000000000000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem countE4 : Nat.card cellE4 = 38 :=
  (count (m := 10) (gs := gensE4) (reps := repsE4) (cs := inksE4) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE5 : List Word := shearGroup 4 2 ++ [[(2, 0), (2, 1), (4, 3), (7, 6), (2, 10)]]

abbrev cellE5 := Orbits 10 gensE5

private def repsE5 : List ℕ := [0, 1, 2, 3, 5, 6, 8, 12, 16, 17, 32, 34, 40, 41, 42, 43, 48, 49, 53, 80, 96, 112, 116, 160, 168, 169, 256, 257, 258, 259, 261, 262, 800, 801, 802, 803, 805, 806]
private def inksE5 : List ℕ := [0x5c53535cca3a3aca53ac53ac35ca35ca5353c5c5a3a3caca5cacc5ca5cacc5caaa0faa0000aa0faa0f0696ff96ff0f06aa96aa0096aa00aa00ff00cc00ff00ccca35a35c5ca335ca3acaa3aca3ac3aca3a35cac5353ac5cacacacacacacacaca0096960069ffff69aaffaaffffaaffaa0f0f0000fffff0f0aa06aacc69aaf0ca,
  0xc43131c473dcdc7331c831c8ec73ec7331314c4ccdcd7373c4c84c8c3b37b373a5f000000000f0a5f06069ff69fff06000693c006900003c00ff00ff00ff00ff73eccd3b3bcdec73dc73cd37cd37dc73dcec73b3ecdcb373737373737373737300696900ffffffff00ff00ffff00ff00f0f00000ffffffffa5603cffff00ff8c,
  0x09060609ecb3b3ec0606060673ec73ec060690903b3becec09069060cdcedcecffff00ffff00ffffff00ffffffffff0000ffffffff00ffffffffff00ffffff00ec733bcdcd3b73ecb3ec3bce3bceb3ecb373ecdc73b3dcecececececececececffffffffff0000ff00ff00ff00000000ffffffff0000ffffff00ff00ff00ff60,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffffff00ff0000ff00ff0000000000000000ff00ff0000ff00ff000000ff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ff00ff0000ff00ff0000000000000000ff00ffff00ff0000,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00ffffffffffff00ffffffffffffffffffff00ffffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ffffffffff00ff00ffffffffffff000000ff000000000000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem countE5 : Nat.card cellE5 = 38 :=
  (count (m := 10) (gs := gensE5) (reps := repsE5) (cs := inksE5) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE6 : List Word := shearGroup 4 2 ++ [[(2, 0), (2, 1), (4, 3), (7, 6), (0, 1), (0, 2), (3, 4), (6, 7), (2, 0), (2, 1), (4, 3), (7, 6), (0, 10), (2, 10)]]

abbrev cellE6 := Orbits 10 gensE6

private def repsE6 : List ℕ := [0, 1, 2, 3, 4, 6, 8, 12, 24, 25, 32, 34, 40, 41, 42, 43, 56, 57, 60, 80, 96, 112, 116, 224, 232, 233, 256, 257, 258, 259, 260, 262, 800, 801, 802, 803, 804, 806]
private def inksE6 : List ℕ := [0x585252584a1a1a4a52a452a4254a254a52528585a1a14a4a58a4854a58a4854a0a0faaffffaa0f0a0f0f960096000f0faa96aa0096aa00aaff0000ccff0000cc4a25a15858a1254a1a4aa1a4a1a41a4a1a254a85251a854a4a4a4a4a4a4a4a4aff9696ff96ffff96aa00aa00ff55ff550f0f0000fffff0f00a0faacc9655f04a,
  0xc43131c473dcdc7331c831c8ec73ec7331314c4ccdcd7373c4c84c8c3b37b37350f055ffff55f050f09900000000f09955003c000055003cff0000ffff0000ff73eccd3b3bcdec73dc73cd37cd37dc73dcec73b3ecdcb3737373737373737373ff0000ff00ffff0055005500fffffffff0f00000ffffffff50993cff00ffff8c,
  0x0a0a0a0adc7373dc0a050a05b3dcb3dc0a0aa0a03737dcdc0a05a050cecdecdc00ffffffffffff00ffff00ff00ffffffff00ffff00ffffffffffff00ffffff00dcb337cece37b3dc73dc37cd37cd73dc73b3dcecb373ecdcdcdcdcdcdcdcdcdcff0000ff00000000ffffffff00ff00ffffffffff0000ffff00ffff0000ffff50,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000ffff00ff0000ff00ffff00ff0000ff000000ff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ff0000ff0000000000000000000000000000000000ffffffff000000,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffffffffffffffffffffff00ffffffffff00ffff00ffffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ffffffffff00ff00ffffffffffff0000ff00000000000000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem countE6 : Nat.card cellE6 = 38 :=
  (count (m := 10) (gs := gensE6) (reps := repsE6) (cs := inksE6) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE7 : List Word := shearGroup 4 2 ++ [[(2, 0), (2, 1), (4, 3), (7, 6), (0, 1), (0, 2), (3, 4), (6, 7), (2, 0), (2, 1), (4, 3), (7, 6), (0, 10), (1, 10), (2, 10)]]

abbrev cellE7 := Orbits 10 gensE7

private def repsE7 : List ℕ := [0, 1, 2, 4, 8, 12, 24, 32, 40, 41, 42, 43, 56, 57, 60, 80, 96, 112, 116, 224, 232, 256, 257, 258, 260, 800, 801, 802, 804]
private def inksE7 : List ℕ := [0xa5a5a5a5a5a5a5a5a55aa55a5aa55aa5a5a55a5a5a5aa5a5a55a5aa5a55a5aa50a0faaffffaa0f0a0f0f000000000f0faa00aa0000aa00aaff0000ffff0000ffa55a5aa5a55a5aa5a5a55a5a5a5aa5a5a55aa55a5aa55aa5a5a5a5a5a5a5a5a5ff0000ff00ffff00aa00aa00ff55ff550f0f0000fffff0f00a0faaff0055f05a,
  0xd17474d12e8b8b2e74e274e2472e472e74741d1db8b82e2ed1e21d2ed1e21d2e50f055ffff55f050f06600000000f06655003c000055003cff0000ffff0000ff2e47b8d1d1b8472e8b2eb8e2b8e28b2e8b472e1d478b1d2e2e2e2e2e2e2e2e2eff0000ffffffffff55005500ff00ff00f0f00000ffff000050663cffff000074,
  0x0a0a0a0aafafafaf0a050a055faf5faf0a0aa0a0fafaafaf0a05a050f5fa5fafff000000000000ff0000ff00ff00000000ff0000ff000000000000ff000000ffaf5ffaf5f5fa5fafafaffafafafaafafaf5faf5f5faf5fafafafafafafafafaf00ffff00ffffffff00000000ffffffff00000000ffffffffff0000ffffffff00,
  0xffffffff50505050ffffffffa050a050ffffffff05055050ffffffff0a05a050ff000000000000ff00ff0000000000ff0000ff00000000ff000000000000000050a0050a0a05a050505005050505505050a050a0a050a05050505050505050500000000000ffff0000000000ff00ff0000000000ffff0000ffffff0000000000,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffffffffffff00ff00ffffffffff00ffff00ffffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffff00000000ffffffff000000000000000000000000]

theorem countE7 : Nat.card cellE7 = 29 :=
  (count (m := 10) (gs := gensE7) (reps := repsE7) (cs := inksE7) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE8 : List Word := shearGroup 4 2 ++ [[(0, 1), (0, 2), (3, 4), (6, 7), (0, 10)]]

abbrev cellE8 := Orbits 10 gensE8

private def repsE8 : List ℕ := [0, 2, 3, 4, 5, 6, 8, 12, 16, 17, 32, 34, 40, 42, 43, 48, 49, 52, 53, 80, 96, 112, 116, 160, 168, 169, 256, 258, 259, 260, 261, 262, 800, 802, 803, 804, 805, 806]
private def inksE8 : List ℕ := [0x8e2b2b8ed47171d42b4d2b4db2d4b2d42b2be8e81717d4d48e4de8d48e4de8d45a0faaffffaa0f5a0f9969ff69ff0f99aa69140069aa0014ffff00ccffff00ccd4b2178e8e17b2d471d4174d174d71d471b2d4e8b271e8d4d4d4d4d4d4d4d4d4ff6969ff69ffff69aaffaaffffaaffaa0f0f0000fffff0f05a9914cc69aaf0d4,
  0x42181842e7bdbde7188118817ee77ee718182424dbdbe7e742812418bd7edbe7aaf000ffff00f0aaf06900ff00fff0690000280000000028ffff00ffffff00ffe77edbbdbddb7ee7bde7db7edb7ebde7bd7ee7db7ebddbe7e7e7e7e7e7e7e7e7ff0000ff00ffff0000ff00ffff00ff00f0f00000ffffffffaa6928ff0000ff18,
  0x0d07070df8f2f2f8070e070ef1f8f1f80707d0d02f2ff8f80d0ed0e04f8ff4f80aff00ffff00ff0aff0900ff00ffff090000ffff0000ffffffffff00ffffff00f8f12f4f4f2ff1f8f2f82f8f2f8ff2f8f2f1f8f4f1f2f4f8f8f8f8f8f8f8f8f8ff0000ff0000000000ff00ff00000000ffffffff0000ffff0a09ff000000ffe0,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0a00ff0000ff000a0009ff00ff000009ffffff00ffff00ff000000ff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ff0000ffff00ff0000ff00ff00000000000000000a09ffffffff0000,
  0x00000000ffffffff00000000ffffffff00000000ffffffff00000000fffffffff5fffffffffffff5fff6fffffffffff6ffff00ffffffff00ffffff00ffffff00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffff00ffffffffff00ff00ffffffffffff0000f5f6000000000000,
  0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem countE8 : Nat.card cellE8 = 38 :=
  (count (m := 10) (gs := gensE8) (reps := repsE8) (cs := inksE8) (steps := 2)
    (by decide +kernel)).trans rfl

def gensE9 : List Word := shearGroup 4 3 ++ [[(2, 0), (2, 1), (4, 3), (7, 6), (5, 0), (4, 1), (5, 3), (8, 6), (2, 10)], [(3, 1), (5, 2), (5, 4), (8, 7), (1, 3), (2, 4), (2, 5), (7, 8), (3, 1), (5, 2), (5, 4), (8, 7), (1, 10), (3, 10)], [(3, 1), (5, 2), (5, 4), (8, 7), (2, 0), (2, 1), (4, 3), (7, 6), (1, 3), (2, 4), (2, 5), (7, 8), (3, 1), (5, 2), (5, 4), (8, 7), (1, 10), (3, 10), (5, 10)]]

abbrev cellE9 := Orbits 10 gensE9

private def repsE9 : List ℕ := [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14, 16, 17, 19, 21, 24, 30, 38, 45, 64, 68, 80, 84, 100, 116, 128, 129, 136, 137, 160, 169, 192, 193, 200, 224, 384, 385, 386, 387, 512, 514, 520, 528, 576, 577, 578, 579, 584, 585, 592, 593, 594, 595, 600, 601, 640, 641, 645, 648, 649, 653, 656, 664, 704, 705, 708, 709, 713, 716, 721, 724, 896, 898, 899, 901, 902, 903, 934]
private def inksE9 : List ℕ := [0xaaaaaaaaaaaaaaaac939c93952a452a4eded7b7b212148483333333399669966aaf0f05555f0f0aaf906f906f906f906aaaaaaaaaaaaaaaaccff00ccccff00cccb3de37c7ce33dcbaaaaaaaaaaaaaaaaa55aa55a5aa55aa5aaaaaaaaaaaaaaaa6969696996969696aaaaaaaaaaaaaaaaffff0f0ff0f0f0f0f9b76117d862d94a,
  0x6c93936cc93636c9f8f1f8f1412841283e3ebcbc494961619d6ed9e6152a51a2f005faa5a5fa05f0996099f999f99960c3ff3c00ffc3003cff333300ff333300c432138c8c1332c433cc33cc33cc33ccb874e2d174b8d1e2ececececececececff6969ff00696900aaffaaff00ff00ff0f0f0000ffff0000bae862d920ac618c,
  0xe3bcbce33dc7c73d234c234c30c030c04747d1d18b8be2e2271b72b1271b72b1005a5affff5a5a006600ff99ff9966003cc3ff3cc33c3cff0000000000000000d7bed7bebed7bed7ffffffffffffffff000000000000000073737373737373730000000000000000ff55ff55ff00ff000f0f0f0fffffffff9c2e88ac8cfb01e0,
  0x238c8c2331c4c431ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000ff3c00003cffffffffffffffffff284128414128412800000000000000000000000000000000ffffffffffffffff0000000000000000fffffffffffffffff0f0f0f0000000008f224391be3b7200,
  0xdc7373dcce3b3bce00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffff00c3ffffc3000000000000000000ffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff6051304041000000,
  0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000,
  0x0000000000000000ffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem countE9 : Nat.card cellE9 = 79 :=
  (count (m := 10) (gs := gensE9) (reps := repsE9) (cs := inksE9) (steps := 1)
    (by decide +kernel)).trans rfl

def gensE10 : List Word := shearGroup 4 3 ++ [[(1, 3), (2, 4), (2, 5), (7, 8), (1, 10)]]

abbrev cellE10 := Orbits 10 gensE10

private def repsE10 : List ℕ := [0, 1, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 25, 26, 27, 32, 33, 34, 35, 40, 41, 42, 43, 48, 49, 52, 53, 56, 57, 58, 59, 60, 61, 62, 63, 64, 68, 80, 96, 112, 116, 128, 129, 136, 137, 160, 161, 168, 169, 192, 200, 201, 224, 225, 232, 256, 257, 258, 259, 260, 261, 262, 263, 320, 321, 322, 323, 324, 325, 326, 327, 512, 520, 522, 528, 536, 538, 576, 577, 584, 585, 586, 587, 592, 593, 594, 595, 600, 601, 640, 644, 648, 649, 652, 653, 656, 657, 664, 665, 704, 705, 708, 709, 712, 713, 716, 717, 720, 721, 728, 729, 768, 769, 770, 771, 772, 773, 774, 775, 800, 801, 802, 803, 804, 805, 806, 807, 832, 833, 834, 835, 836, 837, 838, 839, 864, 865, 866, 867, 868, 869, 870, 871]
private def inksE10 : List ℕ := [0xaaaaaaaaaaaaaaaa55aa55aa55aa55aaaaaaaaaaaaaaaaaa55aa55aa55aa55aaaaaaaaaaaaaaaaaa66f06696669666f0aaaaaaaaaaaaaaaaccff3300ccff3300aa55aa5555aa55aaaaaaaaaaaaaaaaaaaa55aa5555aa55aaaaaaaaaaaaaaaaaa69ffff6900696900aaaaaaaaaaaaaaaaf0f0ffff0000f0f0aaaaaaaaaaaaaaaa,
  0x33cccc3333cccc33cc33cc33cc33cc333333cccc3333ccccccccccccccccccccf0f000ffff00f0f0f0ffff00ff00f0ff3c00ff3c003c3cff00ffcc0000ffcc0033cccc3333cccc33cc33cc33cc33cc333333cccc3333cccccccccccccccccccc96ffff96ff6969ff00ff00ff00ff00ff0000ffffffff0000ccf0cc3ccc3cccf0,
  0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f00ff00000000ff0000ffffffffff00ff00ff00ffff00ff0000ffffff00ffffff0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000ff6969ffff00ff0000ff00ffffff000000000000f0ff00ff00ff0f00,
  0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0ffff00000000ffff00ff0000000000ffffff0000ffff000000ffffff00fffffff0f00f0f0f0ff0f00f0ff0f0f0f00f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffff009696000000000000ff00ffffffffffffffffff00ffff0000fff000,
  0x0f0f0f0f00000000f0f0f0f0ffffffff0f0ff0f000000000f0f00f0fffffffff0000ffffffff000000ff0000000000ffffffffffffffffffff000000ff00000000000000000000000f0ff0f0f0f00f0f00000000000000000f0f0f0f0f0f0f0fffffffffffffffffffffffffff00ff00000000000000000000ffffffff000000,
  0x0000000000000000f0f0f0f0ffffffff0000000000000000f0f00f0fffffffffffffffffffffffffff00ffffffffff000000000000000000000000000000000000000000000000000f0ff0f0f0f00f0f00000000000000000f0f0f0f0f0f0f0fffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000,
  0x0000000000000000f0f0f0f0ffffffff0000000000000000f0f00f0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f00f0f0f0ff0f0fffffffffffffffff0f0f0f0f0f0f0f00000000000000000000000000000000000000000000000000000000000000000,
  0xffffffffffffffff0f0f0f0f00000000ffffffffffffffff0f0ff0f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

theorem countE10 : Nat.card cellE10 = 148 :=
  (count (m := 10) (gs := gensE10) (reps := repsE10) (cs := inksE10) (steps := 1)
    (by decide +kernel)).trans rfl

end Gruppen2048.Flat.Mask
