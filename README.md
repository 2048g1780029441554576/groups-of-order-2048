# The Groups of Order 2048 — Formal Lean 4 Proof

**Main theorem (`Gruppen2048.groups_2048`):** Up to isomorphism, there are exactly

**`1,780,029,441,554,576`**

groups of order `2048 = 2^11` (OEIS [A000001](https://oeis.org/A000001)(2048) / [A000679](https://oeis.org/A000679)(11)).

## Quick Start
- **Short overview (recommended first read):** [`Groups_2048_Explained_EN.pdf`](Groups_2048_Explained_EN.pdf)
- **Full written proof (~197 pages):** [`Proof_Groups_2048_EN.pdf`](Proof_Groups_2048_EN.pdf)
- **Formal specification & main theorem:** [`Types.lean`](Types.lean), [`FinalMeaning.lean`](FinalMeaning.lean), [`Schluss.lean`](Schluss.lean)
- **Independent second-kernel verification log:** [`abschluss.log`](abschluss.log)
- **Complete Lean 4 proof sources (~341 MB compressed, ~7 GB unpacked) & full archive:** see the **[Releases](../../releases)** page (`Beweis_Quellen.tar.zst`, `Beweis_Quellen.tar.zst.ots`, `Gruppen_2048_Alle_Unterlagen.zip`).

## Verification & Trust Base
- **Toolchain:** Lean `v4.37.0` and Mathlib `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`).
- **Axioms:** Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero occurrences of `sorry`, `native_decide`, `implemented_by`, `ofReduceBool`, or `trustCompiler` across all `302,908` `.lean` files (`71,895,323` lines).
- **Independent kernel check (`nanoda` / `lean4lean`):** Fully checked with `nanoda` (`302,904` modules checked, `302,830` transitively reached, `0` failures, `21,738` exports, `29,284,355` proved theorems), with `1,015` bundles (`10,833` modules) additionally checked with `lean4lean`. See [`abschluss.log`](abschluss.log). *(Note: page 2 of the PDFs reflects an earlier morning checkpoint of the `nanoda` run; the completed check is recorded in `abschluss.log`.)*
- **OpenTimestamps proof:** `Beweis_Quellen.tar.zst.ots` is confirmed in Bitcoin block `982295` (30 December 2026).

## SHA-256 Checksums
- `Beweis_Quellen.tar.zst`: `4392abb12691828e6adf12dec3eee44e8d1318dfdcc8d1b5dc84f20a4b126722`
- `Beweis_Quellen.tar.zst.ots`: `5218ba16d058b18ee29cce3919baf9d030fc456e09b13afc00dc414475a19286`
- `Gruppen_2048_Alle_Unterlagen.zip`: `af5303faa6f4882b5e93a0e68190afb5f6a62954c4867b9fcb0e6fa3f6a3529f`
- `Groups_2048_Explained_EN.pdf`: `f9a57c52df5118b2846974012d9866b3fd301f468f77c9f205af6fdbde368df6`
- `Proof_Groups_2048_EN.pdf`: `2f3ef30a3bc1f4d5eabfe8e23c658a10b7ae97a55b34e9826dffb410a74dda0b`

## Transparency
Both the Lean 4 formalization and the accompanying expositions were created with substantial AI assistance and have not yet undergone human peer review. The formal Lean 4 proof (and its independent `nanoda` verification) is authoritative.
