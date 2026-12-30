# The Groups of Order 2048 — Formal Lean 4 Proof

**Main theorem (`Gruppen2048.groups_2048`):** Up to isomorphism, there are exactly

**`1,780,029,441,554,576`**

groups of order `2048 = 2^11` (OEIS [A000001](https://oeis.org/A000001)(2048) / [A000679](https://oeis.org/A000679)(11)).

## Quick Start
- **Short overview (recommended first read):** [`Groups_2048_Explained_EN.pdf`](Groups_2048_Explained_EN.pdf)
- **Full written proof (~197 pages):** [`Proof_Groups_2048_EN.pdf`](Proof_Groups_2048_EN.pdf)
- **German versions / Deutsche Fassungen:** [`Gruppen_2048_Erklaerung_DE.pdf`](Gruppen_2048_Erklaerung_DE.pdf) (overview), [`Beweis_Gruppen_2048_DE.pdf`](Beweis_Gruppen_2048_DE.pdf) (full proof)
- **Formal specification & main theorem:** [`Types.lean`](Gruppen2048/Types.lean), [`FinalMeaning.lean`](Gruppen2048/FinalMeaning.lean), [`Schluss.lean`](Gruppen2048/Schluss.lean)
- **Independent second-kernel verification log:** [`abschluss.log`](abschluss.log)
- **Complete Lean 4 proof sources (~341 MB compressed, ~7 GB unpacked) & full archive:** see the **[Releases](../../releases)** page (`Beweis_Quellen.tar.zst`, `Beweis_Quellen.tar.zst.ots`).

## Repository layout and how to build
The complete proof has 302,908 `.lean` files, which is too many for a normal Git repository. It is therefore split:

| | Contents | Build |
|---|---|---|
| **This repository** | A small Lake project with the definition of `numberOfGroups` and the theorem `numberOfGroups_eq_iff`, which states its meaning in Mathlib terms only. | `lake exe cache get && lake build` (seconds once Mathlib is available) |
| **Release archive** `Beweis_Quellen.tar.zst` | The complete Lake project with all proof files, including its own `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. | see below |

`lake build` in this repository does **not** check the main theorem. `Gruppen2048/Schluss.lean` is included only for reading, because it imports the complete proof.

To build the complete proof:
```bash
tar --zstd -xf Beweis_Quellen.tar.zst
cd Gruppen2048_Lean
lake exe cache get
lake build
```
This takes roughly 1,700 thread hours. The root file `Gruppen2048.lean` imports `Gruppen2048.Schluss`, which contains `groups_2048` and `#print axioms groups_2048`. The existing build was produced in parts on several machines, not in one clean run from the archive. Files that load the whole proof should start with `module` and use `public import`, otherwise the Linux limit `vm.max_map_count` is too small.

## Verification & Trust Base
- **Toolchain:** Lean `v4.37.0` and Mathlib `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`).
- **Axioms:** Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero occurrences of `sorry`, `native_decide`, `implemented_by`, `ofReduceBool`, or `trustCompiler` across all `302,908` `.lean` files (`71,895,323` lines).
- **Independent kernel check (`nanoda` / `lean4lean`):** Fully checked with `nanoda` (`302,904` modules checked, `302,830` transitively reached, `0` failures, `21,738` exports, `29,284,355` proved theorems), with `1,015` bundles (`10,833` modules) additionally checked with `lean4lean`. See [`abschluss.log`](abschluss.log).
- **OpenTimestamps proof:** `Beweis_Quellen.tar.zst.ots` is confirmed in Bitcoin block `982295` (30 December 2026).

## SHA-256 Checksums
- `Beweis_Quellen.tar.zst`: `4392abb12691828e6adf12dec3eee44e8d1318dfdcc8d1b5dc84f20a4b126722`
- `Beweis_Quellen.tar.zst.ots`: `5218ba16d058b18ee29cce3919baf9d030fc456e09b13afc00dc414475a19286`
- `Groups_2048_Explained_EN.pdf`: `81720f5aee54c365b69493f901460773081d2ec7a2788cd8382179c849fbc14c`
- `Proof_Groups_2048_EN.pdf`: `2f3ef30a3bc1f4d5eabfe8e23c658a10b7ae97a55b34e9826dffb410a74dda0b`
- `Gruppen_2048_Erklaerung_DE.pdf`: `940765994205329b30c1610a59a4f91352a14712466d4650605f4b359f652b17`
- `Beweis_Gruppen_2048_DE.pdf`: `51c7652b99da87188fdf78158d65ae8d3bbf7567a45bc8a67412686fc547c34f`

## Transparency
Both the Lean 4 formalization and the accompanying expositions were created with substantial AI assistance and have not yet undergone human peer review. The formal Lean 4 proof (and its independent `nanoda` verification) is authoritative.

For those who came here via the link on leanprover.zulipchat.com: I was suspended for 1 day for using AI in my posts. In my first post, I used my own words and just had it translated by DeepL, and my AI only gave me the list of files I was supposed to mention. In the second message—which wasn’t important at all—I just wrote about my previous experiments with number sequences and my brother’s AI. That was written entirely by the AI, but that wasn’t important either.

## License
Everything in this repository and in its release archive is available under the [Apache License 2.0](LICENSE), the license Mathlib uses.
