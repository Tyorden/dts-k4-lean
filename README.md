# Fifteen (n,4) difference triangle sets, checked in Lean 4

**Author:** Tyler Satchel Orden, independent researcher, ORCID 0009-0004-9205-7422.

Craig Vander Galien contributed the sets and the Lean proofs for n = 23, 25 and 26 (see Use of AI). Problem 8.1 in Section 8 of [Orden's preprint](https://doi.org/10.5281/zenodo.24764695) asks whether m(23,4) = 231.

**Registry:** The original twelve sets are in Palomar entry PALOMAR-2026-12-07-000027, registered 7 December 2026 for commit f32e637 of this repository: https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000027&version=1 . Palomar checks by machine and by an automated review; no person read the proofs for Palomar. The sets for n = 23, 25 and 26 are not in that entry.

For every n from 16 to 26 there is an explicit (n,4) difference triangle set whose scope equals the proved lower bound, so the least scope is 10n for even n and 10n + 1 for odd n. Lean 4 checks both the sets and the bound. Four further perfect sets have small sums of lengths (n = 16 with 2333, n = 18 with 2948, n = 18 with 2950, n = 20 with 3637).

Every computed property of each set (rulers, differences, scope, sum of lengths) is checked inside Lean's kernel (`decide +kernel`); optimality follows from the two general bounds. No `native_decide` is used, and no proof uses `sorry` (only `Challenge.lean`, the registry's statement file, has `sorry` placeholders, by design). The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions (DTS/Defs.lean)

- A ruler is a list of naturals. `IsRuler r`: `r` has exactly five entries, the first is 0, and they are strictly increasing.
- `rulerDiffs r`: the differences y - x for every mark x and every mark y after it (ten numbers for a ruler of five marks). `diffs R`: the differences of all rulers of `R`, in one list.
- `IsDTS n R`: `R` is a list of `n` rulers, each `IsRuler`, and `diffs R` has no repeated entry. This is an (n,4) difference triangle set.
- `scope R`: the largest mark of `R`. `sumLen R`: the sum over the rulers of their largest marks.
- `IsPerfect n R`: `diffs R` is a permutation of the list 1, 2, ..., 10n.

## What is proved

General bounds (DTS/LowerBound.lean), for every n and every list of rulers R:

- `DTS.scope_ge`: if `IsDTS n R`, then 10n ≤ `scope R`.
- `DTS.scope_ge_odd`: if `IsDTS n R` and n is odd, then 10n + 1 ≤ `scope R` (the parity argument: each ruler has an even number of odd differences, while 1, ..., 10n contains 5n odd numbers).

For each of the fifteen sets (DTS/Sets.lean; the sets are in DTS/Data.lean):

| Lean name | Source file | Main theorem `<name>_main` states |
|---|---|---|
| `S16` | dts_16_4_scope160_perfect.txt | `IsDTS 16`, scope 160, perfect, sum of lengths 2337 |
| `S17` | dts_17_4_scope171.txt | `IsDTS 17`, scope 171, differences a permutation of 1, ..., 171 without 166, sum of lengths 2639 |
| `S18` | dts_18_4_scope180_perfect.txt | `IsDTS 18`, scope 180, perfect, sum of lengths 2958 |
| `S19` | dts_19_4_scope191.txt | `IsDTS 19`, scope 191, differences a permutation of 1, ..., 191 without 176, sum of lengths 3290 |
| `S20` | dts_20_4_scope200_perfect.txt | `IsDTS 20`, scope 200, perfect, sum of lengths 3646 |
| `S21` | dts_21_4_scope211.txt | `IsDTS 21`, scope 211, differences a permutation of 1, ..., 211 without 190, sum of lengths 4022 |
| `S22` | dts_22_4_scope220_perfect.txt | `IsDTS 22`, scope 220, perfect, sum of lengths 4403 |
| `S23` | dts23_4.txt | `IsDTS 23`, scope 231, differences a permutation of 1, ..., 231 without 224, sum of lengths 4815 |
| `S24` | dts_24_4_scope240_perfect.txt | `IsDTS 24`, scope 240, perfect, sum of lengths 5239 |
| `S25` | dts25_4.txt | `IsDTS 25`, scope 251, differences a permutation of 1, ..., 251 without 234, sum of lengths 5677 |
| `S26` | dts26_4.txt | `IsDTS 26`, scope 260, perfect, sum of lengths 6143 |
| `S16_2333` | dts_16_4_scope160_perfect_sumlen2333.txt | `IsDTS 16`, scope 160, perfect, sum of lengths 2333 |
| `S18_2948` | dts_18_4_scope180_perfect_sumlen2948.txt | `IsDTS 18`, scope 180, perfect, sum of lengths 2948 |
| `S18_2950` | dts_18_4_scope180_perfect_sumlen2950.txt | `IsDTS 18`, scope 180, perfect, sum of lengths 2950 |
| `S20_3637` | dts_20_4_scope200_perfect_sumlen3637.txt | `IsDTS 20`, scope 200, perfect, sum of lengths 3637 |

Each set also has `<name>_optimal`: for every R with `IsDTS n R`, `scope <name>` ≤ `scope R`. That is, the set has the least scope of all (n,4) difference triangle sets. It follows from the set's scope and `scope_ge` (even n) or `scope_ge_odd` (odd n).

The parts of each main theorem are also separate theorems: `<name>_isDTS`, `<name>_scope`, `<name>_diffs`, `<name>_sumLen`, with the kernel checks `<name>_rulers` (n rulers, each `IsRuler`) and `<name>_sorted` (the differences, sorted by insertion sort, equal 1, ..., 10n, or 1, ..., scope without the unused value).

How each is closed: `<name>_rulers`, `<name>_sorted`, `<name>_scope` and `<name>_sumLen` by `decide +kernel`; `<name>_diffs`, `<name>_isDTS`, `<name>_main` and `<name>_optimal` by short term proofs from these and from the general lemmas. `scope_ge` and `scope_ge_odd` are ordinary proofs (simp, omega, interval_cases) using Mathlib list lemmas.

## What is NOT proved

- That no set attaining these scopes was known before. That is a statement about the literature, not about the sets.
- Anything about the search that found the sets (the program, its correctness, its running times or the run logs).
- The consequence for the published memory limit of higher-order staircase codes (Zenodo README, section "Sum of lengths"), and the sum-of-lengths lower bound 9n^2 + 3n/2 that the README cites. The Lean files state the sums of lengths of the sets, nothing more.
- That the four low sum-of-lengths sets are optimal or near optimal in sum of lengths.
- The other parts of the preprint's Lemma 2.2 (a perfect set needs even n; for odd n and scope 10n + 1 the unused value is even; scope 10n forces perfect). Only its first sentence, the scope bound, is proved.
- The least scope for any n outside the range 16 to 26.

## Build

Lean 4.35.0 (`leanprover/lean4:v4.35.0`) and Mathlib v4.35.0 (commit 56a00585 in lake-manifest.json), as in the author's earlier Lean projects. Mathlib is used for list lemmas and tactics in the general lower bounds, and `Challenge.lean` imports it as the registry asks; the definitions and the checks of the sets need only Lean core.

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean --run tools/CompareStatements.lean $(cat tools/compare_names.txt)
```

`lake build` builds the libraries `DTS`, `Challenge` and `Solution`; the 32 `sorry` warnings come from `Challenge.lean` and are intended (it holds the statements only). For the original twelve sets, the author's build reused an already built Mathlib v4.35.0 (`.lake/packages` is a local link to it, not committed) with network access denied; a clean build took 33 s (BUILD_LOG.txt).

On Linux with Bubblewrap installed, run the registry checker with `lake comparator --config comparator.json` and `lake comparator --config comparator.json --paranoid`.

Put the fifteen text files listed under [Data files](#data-files) in one folder. `python3 tools/gen_lean.py <folder>` regenerates DTS/Data.lean, DTS/Sets.lean and Challenge.lean from the Zenodo files and refuses if a file disagrees with the stated values; `python3 tools/verify_dts.py <folder>` is a separate Python check. The Lean kernel checks every claim independently of these scripts.

## Files

- `DTS/Defs.lean` (definitions), `DTS/LowerBound.lean` (the two general bounds), `DTS/Data.lean` (the fifteen sets, generated), `DTS/Sets.lean` (the claims about the sets, generated), `DTS.lean` (imports all four).
- Registry files, laid out as in the author's earlier Palomar entries: `Challenge.lean` (the definitions, the fifteen sets and the 32 statements with `sorry`; imports only Mathlib; generated from DTS/Defs.lean, the Zenodo files and tools/challenge_header.txt), `Solution.lean` (imports `DTS`; adds no declaration), `comparator.json` (the 32 compared theorems and the three permitted axioms), `formalization.yaml` (registry metadata, v0.4), `LICENSE` (MIT).
- `Axioms.lean` (prints the axioms of the 32 theorems), `tools/CompareStatements.lean` (a local stand-in for Comparator: checks that each compared theorem has the same type in Challenge and Solution, that every constant behind it is identical in both, and that its proof uses only the three permitted axioms; it does not replay proofs through a kernel), `tools/compare_names.txt`.
- `INDEPENDENT_STATEMENT_AUDIT_2026-12-02_OPUS.md` (independent statement audit of the original twelve sets by a fresh Claude Opus 5.5 agent that did not write the formalization, 2 December 2026: faithful after prose fixes, all applied; no change to any Lean statement), `STATEMENT_AUDIT.md` (the earlier self-audit by the writing session), `BUILD_LOG.txt`. (`PALOMAR_ENTRY_DRAFT.md` and `PALOMAR_STEPS_FOR_TYLER.md` are internal notes, kept out of the repository by `.gitignore`.)

## Checks run on the author's machine for the original twelve sets (BUILD_LOG.txt)

- Clean `lake build`: success, no warning except the 26 intended `sorry` placeholders in `Challenge.lean`.
- `tools/CompareStatements.lean` on the 26 names of comparator.json: `RESULT: PASS` (every type identical, 0 differing constants, only the three permitted axioms).
- `lake env leanchecker DTS.Data DTS.Defs DTS.LowerBound DTS.Sets DTS Solution`: exit 0.
- `lake comparator --config comparator.json` (the registry's checker) could not run: on macOS it stops because its sandbox needs Linux (`bwrap`). Palomar runs it, with Lean's kernel and the NanoDa kernel, on its own machines. The NanoDa and con-ron kernels were not run locally.

## Checks on Linux for all fifteen sets

Craig Vander Galien reports that on 14 December 2026 `lake build`, the statement comparison and `leanchecker` passed on Linux, that Comparator accepted all 32 theorems in both modes, and that with `--paranoid` Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron all accepted the proofs. On 18 December 2026 commit 6ef7755 was built again on macOS with Lean 4.35.0: `lake build` passed and the axiom output below was reproduced. The Comparator and kernel runs were not repeated there.

## Axioms

Output of `lake env lean Axioms.lean` for the 32 theorems named in comparator.json (reported 14 December 2026; reproduced 18 December 2026).

```
'DTS.scope_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.scope_ge_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S17_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S19_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S21_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S22_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S23_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S24_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S25_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S26_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_2333_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2948_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2950_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_3637_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S17_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S19_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S21_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S22_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S23_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S24_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S25_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S26_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S16_2333_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2948_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S18_2950_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'DTS.S20_3637_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `Lean.ofReduceBool` (which `native_decide` would add) and no `sorryAx`.

## Data files

The twelve files starting with `dts_` are from [Tyler Satchel Orden's Zenodo record](https://doi.org/10.5281/zenodo.24764695) (version 7, 2 December 2026). The other three are in [Craig Vander Galien's Zenodo record](https://doi.org/10.5281/zenodo.25161089) (this DOI resolves to the latest version of that record; version 1.7 is 10.5281/zenodo.25180047).

- `codes-and-proofs-v1.zip` contains `additional/dts23_4.txt`.
- `codes-and-proofs-v1_1.zip` contains `v1_1/dts25_4.txt`.
- `codes-and-proofs-v1_2.zip` contains `v1_2/dts26_4.txt`.

SHA-256 of the files copied into DTS/Data.lean by tools/gen_lean.py:

| File | SHA-256 |
|---|---|
| dts_16_4_scope160_perfect.txt | 11e57c2a1447c28d4d78e3ddc38710f8f6e2986ad6d7dc8fa4cf7c8e5747934d |
| dts_17_4_scope171.txt | 505e2e85d863a3e2ca913a100a451bb4a97c07deee76215ea4050a799d395380 |
| dts_18_4_scope180_perfect.txt | c6d5b29ae1f20fa819e597f7a335c30b36e2c62098f50c3c607a1f9d3b949f15 |
| dts_19_4_scope191.txt | cdb1b6e64f78b72319b9c5db4711439144676a8eb7f74b3d96963695c44ff438 |
| dts_20_4_scope200_perfect.txt | 61c49f6fc882c031eadc8c8e5410e328054236cf3be9fb50b08d3f7e7c51e522 |
| dts_21_4_scope211.txt | a78c06ce6d22341a2991124a643c3edf4cefcee7335024d33713cc6fe8baf54c |
| dts_22_4_scope220_perfect.txt | 325e9f8dc1cfa43146718e378d5458aa9f3db4e7267521e2537aa08b386dc500 |
| dts23_4.txt | 4f105174274777269b43d4cbbecf3508d23cf6ca34c69e8371443f7a4182976b |
| dts_24_4_scope240_perfect.txt | d45f92c6689dc2952fe2fc922225932cba390de9ac956ef26b60e1da4ef9ae41 |
| dts25_4.txt | a153487805082f50d5cef0edf331ffe9eb053706051549b6945497c9e5efac56 |
| dts26_4.txt | 7cfd90c68d9e6e1285b9145404017bb2ca1160c403bd0394260ff3179c5e5c5a |
| dts_16_4_scope160_perfect_sumlen2333.txt | 1d09db8f835db9e7dac770cd2c271b3ff911a6aa34e82b43c81e20db1c9f6bda |
| dts_18_4_scope180_perfect_sumlen2948.txt | 5415f6f8776fad84af3a5101dcb23ec0612729c3fb6cc098758bb13cd5451f3e |
| dts_18_4_scope180_perfect_sumlen2950.txt | b7d58946b31e42297942f26d9b0f7fb1f8bb985fac6b3bb2e42d61197716c2a3 |
| dts_20_4_scope200_perfect_sumlen3637.txt | 1e360ab58089c8deff9f0fd921404bc7d5e102e972c19dfebaf6ced1ea4cb11d |

## How to cite

If you use these results or files, please cite both:

- T. S. Orden, "A structured search for (n,4) difference triangle sets, and optimal sets for 16 <= n <= 22 and n = 24", Zenodo, 2026. https://doi.org/10.5281/zenodo.24064864 (this link always opens the newest version: the paper, the sets, the search code and the run logs; the paper is a preprint, not yet refereed).
- T. S. Orden, dts-k4-lean (Lean 4 proofs), https://github.com/Tyorden/dts-k4-lean .

For n = 23, 25 and 26 please also cite Craig Vander Galien, [New lower bounds and exact values for subspace codes, permutation codes and difference triangle sets, and upper bounds for non-binary codes](https://doi.org/10.5281/zenodo.25161089), Zenodo, 2026.

Work that builds on these definitions and lower-bound proofs is welcome as a pull request.

A machine-readable citation for the repository and Orden's paper is in `CITATION.cff`.

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: it wrote and ran the search code that found the sets and the checking code, checked the results and the literature, and assisted with the writing throughout; the text is my own and I take full responsibility for it.

Craig Vander Galien reports that the Lean proofs for n = 23, 25 and 26 were generated with OpenAI Codex and reviewed with Google Gemini. He is responsible for that contribution.

## License

MIT for everything in this repository, including the copies of the sets written into the Lean files. The original twelve sets are also published in the Zenodo record (10.5281/zenodo.24764695) under CC BY 4.0.
