# Building and checking the Lean proof

[Back to the overview](README.md)

## What is where
The complete proof has 302,908 `.lean` files, which is too many for a normal Git repository. It is therefore split:

| | Contents | Build |
|---|---|---|
| **This repository** | A small Lake project with the definition of `numberOfGroups` and the theorem `numberOfGroups_eq_iff`, which states its meaning in Mathlib terms only. For reading, it also contains the general part of the proof: 2,254 files in [`Gruppen2048/`](Gruppen2048). | `lake exe cache get && lake build` (seconds once Mathlib is available) |
| **Release archive** [`Beweis_Quellen.tar.zst`](https://github.com/2048g1780029441554576/groups-of-order-2048/releases/download/v1.0/Beweis_Quellen.tar.zst) (358 MB, on the [Releases](https://github.com/2048g1780029441554576/groups-of-order-2048/releases) page, not in the file list above) | The complete Lake project with all proof files, including its own `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. | see [below](#building-the-complete-proof) |

`lake build` in this repository does **not** check the main theorem. It builds only `Types.lean` and `FinalMeaning.lean`. Many of the other files import generated calculation steps (about 300,000 files) that exist only in the release archive, so they are here for reading and cannot be built from this repository alone.

`lake env lean Challenge.lean` checks that the main statement is well formed. This file contains only the statement, so that it can be read on its own, with the placeholder `sorry` where the proof would go. **The complete proof contains no `sorry`.** `Solution.lean` has the same statement with its proof. It needs the complete build: copy it into the unpacked release project and, after `lake build`, run `lake env lean Solution.lean`. This checks the derivation and prints the axioms used.

## Building the complete proof
Download the archive from the [Releases](https://github.com/2048g1780029441554576/groups-of-order-2048/releases) page, then:
```bash
tar --zstd -xf Beweis_Quellen.tar.zst
cd Gruppen2048_Lean
lake exe cache get
lake build
```
This takes roughly 1,700 thread hours. The root file `Gruppen2048.lean` imports `Gruppen2048.Schluss`, which contains `groups_2048` and `#print axioms groups_2048`. The existing build was produced in parts on several machines, not in one clean run from the archive. Files that load the whole proof should start with `module` and use `public import`, otherwise the Linux limit `vm.max_map_count` is too small.

**Resources (estimates).** Most modules need at most about 2.5 GB of RAM, a few close to 5 GB. Total memory therefore depends on the number of parallel jobs. Our build ran with up to 30 threads under a 48 GB limit on a 64 GB machine. Plan for about 250 GB of disk space for the build output. A single uninterrupted build from the archive has not been tested. `comparator` has been run only on the statement-level theorem `numberOfGroups_eq_iff`, not on the complete proof: exporting the whole environment at once was not feasible on our hardware.

## SHA-256 Checksums
- `Beweis_Quellen.tar.zst`: `4392abb12691828e6adf12dec3eee44e8d1318dfdcc8d1b5dc84f20a4b126722`
- `Beweis_Quellen.tar.zst.ots`: `5218ba16d058b18ee29cce3919baf9d030fc456e09b13afc00dc414475a19286`
- `docs/en/Groups_2048_Explained_EN.pdf`: `81720f5aee54c365b69493f901460773081d2ec7a2788cd8382179c849fbc14c`
- `docs/en/Proof_Groups_2048_EN.pdf`: `2f3ef30a3bc1f4d5eabfe8e23c658a10b7ae97a55b34e9826dffb410a74dda0b`
- `docs/de/Gruppen_2048_Erklaerung_DE.pdf`: `940765994205329b30c1610a59a4f91352a14712466d4650605f4b359f652b17`
- `docs/de/Beweis_Gruppen_2048_DE.pdf`: `51c7652b99da87188fdf78158d65ae8d3bbf7567a45bc8a67412686fc547c34f`
