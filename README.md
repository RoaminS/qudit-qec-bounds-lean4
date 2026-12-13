# Formal Lean 4 Upper Bounds for Nonbinary Qudit Quantum Stabilizer Codes ($q \in \{3, 5, 7\}$, $n \le 100$)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the nonbinary quantum MacWilliams identity, Rains's nonbinary quantum shadow positivity for arbitrary finite fields $\mathbb{F}_q$ and unitary additive characters, the odd-characteristic quantum MDS fiber-parity obstruction (Bush parity bound), and **81 explicit non-existence theorems** tightening 81 open upper bounds relative to the historical `lower`/`old_upper` values recorded in [`deliverable/qudit_qec_updates_v1.csv`](deliverable/qudit_qec_updates_v1.csv), reported as transcribed from Markus Grassl's nonbinary QECC tables ([codetables.de/QECC](https://www.codetables.de/QECC/), snapshot December 12, 2026, $n \le 100$).

| Local dimension $q$ | Snapshot open cells ($n \le 100$) | Tightened CSV upper bounds | Of which $k = 0$ | Intervals closed (vs. CSV lower bound) |
|---:|---:|---:|---:|---:|
| 3 | 4,063 | 1 | 0 | **1** (`[[11, 5]]_3 = 3`) |
| 4 | 4,261 | 0 | 0 | 0 |
| 5 | 4,254 | 34 | 6 | **3** (`[[27, 21]]_5 = 3`, `[[28, 20]]_5 = 4`, `[[29, 19]]_5 = 5`) |
| 7 | 4,138 | 46 | 1 | **2** (`[[51, 45]]_7 = 3`, `[[52, 44]]_7 = 4`) |
| **Total** | **16,716** | **81** | **7** | **6** |

## Scope, `Type 0` Universe, and Honesty Notes

- **90 comparator declarations**: 9 structural theorems (`Qudit.macWilliams`, `Qudit.rains`, `Qudit.parityBound`, `Qudit.oddMDS`, `Qudit.monoD`, `Qudit.not_code_of_next_n`, `Qudit.monoK`, `Qudit.shadowBound`, `Qudit.shadowPositiveRate`) plus 81 explicit cell exclusions (`Qudit.cell_3_11_5` .. `Qudit.cell_7_96_0`).
- **Degenerate codes & zero-rate convention**: All 74 positive-rate theorems (`k > 0`) prove `¬ IsQuditStabilizerCode q n k d` with **no purity restriction** (degenerate stabilizer codes are fully included). For the 7 zero-rate cells (`k = 0`), where $S = S^\perp$ makes the stabilizer-distance condition vacuous, the formal statements use `¬ TableCode q n 0 d`, matching `codetables.de`'s self-dual minimum nonzero stabilizer weight convention.
- **`Type 0` universe scope**: `IsQuditStabilizerCode` and `TableCode` quantify over finite fields `F : Type` (`Type 0`). Because every finite field of cardinality $q$ is isomorphic to a finite field in `Type 0`, this covers all finite fields up to isomorphism.
- **Historical comparison scope (transcribed CSV inputs) & upper bounds only**: Lean certifies only the 81 upper-bound exclusions. The 81 improvement counts and 6 closed intervals combine these certified upper bounds with the historical `lower` and `old_upper` values recorded in `deliverable/qudit_qec_updates_v1.csv`, reported as transcribed from the author's December 12, 2026 retrieval of `codetables.de/QECC/`. The four raw third-party HTML files (`q3.html`..`q7.html`) from `codetables.de` are not redistributed in this Apache-2.0 repository; consequently, the standalone verifier `deliverable/check_certificates_v1.py` checks all 81 parity/shadow certificates and 810 mutation tests mathematically while treating the CSV's transcribed `lower` and `old_upper` entries as historical inputs. Bush's parity obstruction and Rains's shadow bound are classical methods; no exhaustive bibliographic priority claim is made.
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `QuditQEC.lean`, `QuditQEC/*.lean`). `Challenge.lean` (253 lines, 9.3 KiB) intentionally contains **90 deliberate `sorry` placeholders** as the Palomar audit surface.

## Historical Snapshot Provenance (2026-12-12)

For audit provenance (without redistributing third-party HTML), the four archived `codetables.de/QECC/` pages retrieved on `2026-12-12` (indexed by $Q = q^2$) from which `deliverable/qudit_qec_updates_v1.csv` was transcribed had the following query URLs and SHA-256 digests:

| Local dim $q$ | Query URL (`2026-12-12`) | Archived HTML SHA-256 |
|---:|---|---|
| `3` ($Q=9$) | `https://www.codetables.de/QECC/Tables_color.php?q=9&n0=1&n1=100&k0=0&k1=100` | `3a2c42888fb7f49b15d88133a154bb6f190d1387f50b0555afb0d97e4331a3f6` |
| `4` ($Q=16$) | `https://www.codetables.de/QECC/Tables_color.php?q=16&n0=1&n1=100&k0=0&k1=100` | `6a69d743f623e0eabcfd465f47909332be7c554e78470e03c61c31539e93129b` |
| `5` ($Q=25$) | `https://www.codetables.de/QECC/Tables_color.php?q=25&n0=1&n1=100&k0=0&k1=100` | `e75b04d22fa73aab8659cbc1f67c184c0fa205ecd959e7fe0e60bcc84c354c26` |
| `7` ($Q=49$) | `https://www.codetables.de/QECC/Tables_color.php?q=49&n0=1&n1=100&k0=0&k1=100` | `2c3e755218e25dd9a98b4c9fc7a2e91f1df45bba25e5d0037eb6dbad0a26ca89` |

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (90 declarations)
lake comparator --config comparator.json

# 3. Independently verify all 81 parity/shadow certificates and 810 mutation tests
python3 -B deliverable/check_certificates_v1.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- Full 81-entry CSV table: [`deliverable/qudit_qec_updates_v1.csv`](deliverable/qudit_qec_updates_v1.csv)
- 81 exact parity and shadow certificates: [`deliverable/dual_v1.json`](deliverable/dual_v1.json)
- Standalone Python certificate & mutation verifier: [`deliverable/check_certificates_v1.py`](deliverable/check_certificates_v1.py)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
