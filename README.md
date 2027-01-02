# The Groups of Order 2048 — Formal Lean 4 Proof

**Main theorem (`Gruppen2048.groups_2048`):** Up to isomorphism, there are exactly

**`1,780,029,441,554,576`**

groups of order `2048 = 2^11` (OEIS [A000001](https://oeis.org/A000001)(2048) / [A000679](https://oeis.org/A000679)(11)).

**Three related projects:** **Order 2048, with Lean proof** (this one) · [Orders 2ⁿ·p and 4096](https://github.com/2048g1780029441554576/groups-of-order-2n-p) · [Order 8192, formulas and further orders](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas)

**How this was made:** The proof, the programs and the texts were produced almost entirely by AI systems under human direction. No mathematician has reviewed them yet. The number does not rest on trusting the AI: Lean checks every step, and [`Challenge.lean`](Challenge.lean) shows on half a page exactly what is proved. As far as we know, nobody outside this project has repeated the full Lean build yet.

**Computing the number is cheap, proving it is not:** The program in [`computation/`](computation) recomputes the number from scratch in about 24 seconds on a single thread. It needs only a C++ compiler and Python, without GAP or the SmallGroups library. It is a check, not a proof: you have to trust the program and the mathematics behind it. Building the Lean proof takes roughly 1,700 thread hours, because Lean has to justify every step. Short explanation: [English](docs/en/Recomputing_2048_EN.pdf), [Deutsch](docs/de/Nachrechnen_2048_DE.pdf).

## Results at a glance
| Order | Number of groups | Status |
|---|---:|---|
| **2048** = 2¹¹ | **1,780,029,441,554,576** | **proved in Lean** (this repository) |
| 4096 = 2¹² | 1,058,184,632,723,559,329,137 | computed, [written proof](https://github.com/2048g1780029441554576/groups-of-order-2n-p), not verified in Lean |
| 8192 = 2¹³ | 28,879,247,138,101,957,041,153,318,843 | computed, [written proof](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas), not verified in Lean |
| 3072 = 2¹⁰·3 | 3,183,693,114,638 | computed, [written proof](https://github.com/2048g1780029441554576/groups-of-order-2n-p), not verified in Lean |
| 6144 = 2¹¹·3 | 214,600,161,159,712,839 | computed, [written proof](https://github.com/2048g1780029441554576/groups-of-order-2n-p), not verified in Lean |
| Further orders and families | see the [third repository](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas) | computed, mostly not verified in Lean |

## Where to find what
| | English | Deutsch |
|---|---|---|
| **Short overview** (start here) | [`Groups_2048_Explained_EN.pdf`](docs/en/Groups_2048_Explained_EN.pdf) (12 pages) | [`Gruppen_2048_Erklaerung_DE.pdf`](docs/de/Gruppen_2048_Erklaerung_DE.pdf) (13 Seiten) |
| **Full written proof** | [`Proof_Groups_2048_EN.pdf`](docs/en/Proof_Groups_2048_EN.pdf) (199 pages) | [`Beweis_Gruppen_2048_DE.pdf`](docs/de/Beweis_Gruppen_2048_DE.pdf) (205 Seiten) |
| **How the proof came about** | [Summary](docs/en/History_Summary_EN.pdf) (2 pages), [detailed chronicle](docs/en/History_Chronicle_EN.pdf) (41 pages) | [Zusammenfassung](docs/de/Entstehung_Zusammenfassung_DE.pdf) (2 Seiten), [ausführliche Chronik](docs/de/Entstehung_Chronik_DE.pdf) (41 Seiten) |
| **All results and methods** | [Methods and guide to the proofs](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas/blob/main/docs/en/Methods_and_guide_to_the_proofs_EN.pdf) (18 pages): main ideas for all orders and where to find each proof | [Methoden und Wegweiser](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas/blob/main/docs/de/Methoden_und_Wegweiser_zu_den_Beweisen_DE.pdf) (19 Seiten): die wichtigsten Ideen für alle Ordnungen und wo welcher Beweis steht |
| **Further orders** (mostly **not** verified in Lean) | [Orders 2ⁿ·p and 4096](https://github.com/2048g1780029441554576/groups-of-order-2n-p), [order 8192 and further orders](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas) | [Ordnungen 2ⁿ·p und 4096](https://github.com/2048g1780029441554576/groups-of-order-2n-p), [Ordnung 8192 und weitere](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas) |
| **What does a typical group look like?** | [Our exact numbers compared with a 2026 preprint](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas/blob/main/docs/en/Typical_groups.md) on almost all finite groups | [Unsere genauen Zahlen im Vergleich](https://github.com/2048g1780029441554576/groups-of-order-8192-and-formulas/blob/main/docs/de/Typische_Gruppen.md) mit einem Vorabdruck von 2026 |

| Computation without Lean | |
|---|---|
| [`computation/`](computation) | Program that recomputes the number in seconds, with checks for the orders 2 to 1024 |
| [`random-group/`](random-group) | Program that chooses a group of order 2048 (or a smaller power of 2) at random, every isomorphism type with the same probability |

| Lean | |
|---|---|
| [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean) | The main statement on half a page, using only Mathlib notions, and its derivation from the complete proof |
| [`Types.lean`](Gruppen2048/Types.lean), [`FinalMeaning.lean`](Gruppen2048/FinalMeaning.lean), [`Schluss.lean`](Gruppen2048/Schluss.lean) | Definition of the number, its meaning, and the main theorem |
| [`Gruppen2048/`](Gruppen2048) | General part of the proof, 2,254 files, [sorted by topic](Gruppen2048/README.md) |
| [Releases](https://github.com/2048g1780029441554576/groups-of-order-2048/releases) | Complete Lean sources, [`Beweis_Quellen.tar.zst`](https://github.com/2048g1780029441554576/groups-of-order-2048/releases/download/v1.0/Beweis_Quellen.tar.zst) (358 MB, about 7 GB unpacked), and its timestamp |
| [`verification/abschluss.log`](verification/abschluss.log) | Log of the independent check with a second kernel |

**Found an error or have a question?** Please open an [issue](https://github.com/2048g1780029441554576/groups-of-order-2048/issues). Short hints are welcome, too.

## Building the Lean proof
The complete proof has 302,908 `.lean` files. They are in the [release archive](https://github.com/2048g1780029441554576/groups-of-order-2048/releases), not in this repository, and building them takes roughly 1,700 thread hours. `lake build` in this repository checks only the definition of the number and its meaning, **not** the main theorem.

[`BUILD.md`](BUILD.md) has the instructions, the memory and disk space needed, and the SHA-256 checksums.

## Verification & Trust Base
- **Toolchain:** Lean `v4.37.0` and Mathlib `v4.37.0` (`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`).
- **Axioms:** Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero occurrences of `sorry`, `native_decide`, `implemented_by`, `ofReduceBool`, or `trustCompiler` across all `302,908` `.lean` files (`71,895,323` lines).
- **Independent kernel check (`nanoda` / `lean4lean`):** Fully checked with `nanoda` (`302,904` modules checked, `302,830` transitively reached, `0` failures, `21,738` exports, `29,284,355` proved theorems), with `1,015` bundles (`10,833` modules) additionally checked with `lean4lean`. See [`abschluss.log`](verification/abschluss.log).
- **Limitation of this second check (found 2 January 2027):** The exports were checked one by one, and our own script then checked that they fit together. That script could be fooled by a specially constructed name containing a null character. We found this ourselves and fixed the script, but the run was not repeated because the compiled files no longer exist. We have no sign that the proof is affected: none of the `302,908` `.lean` files in the release archive contains a null character, a quoted name (`«…»`) or the usual commands for adding declarations directly (`addDecl`). The check by Lean's own kernel during the build does not use this script.
- **Not done:** `comparator` was run only on the statement-level theorem `numberOfGroups_eq_iff`, not on the complete proof, which was too large to export at once ([details](BUILD.md#building-the-complete-proof)).
- **OpenTimestamps proof:** `Beweis_Quellen.tar.zst.ots` is confirmed in Bitcoin block `982295` (30 December 2026).

## Transparency
The formal Lean 4 proof, together with its independent `nanoda` verification, is authoritative. If a derivation in one of the PDFs contains an error, the Lean proof is not affected.

For those who came here via the link on leanprover.zulipchat.com: I was suspended for 1 day for using AI in my posts. In my first post, I used my own words and just had it translated by DeepL, and my AI only gave me the list of files I was supposed to mention. In the second message—which wasn’t important at all—I just wrote about my previous experiments with number sequences and my brother’s AI. That was written entirely by the AI, but that wasn’t important either.

## License
Everything in this repository and in its release archive is available under the [Apache License 2.0](LICENSE), the license Mathlib uses.
