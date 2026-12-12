# Formal Lean 4 Upper Bounds for Nonbinary Qudit Quantum Stabilizer Codes ($q \in \{3, 5, 7\}$, $n \le 100$)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of the nonbinary quantum MacWilliams identity, Rains's nonbinary quantum shadow positivity for arbitrary finite fields $\mathbb{F}_q$ and unitary additive characters, the odd-characteristic quantum MDS fiber-parity obstruction (Bush parity bound), and **81 explicit non-existence theorems** tightening 81 open upper bounds relative to Markus Grassl's nonbinary QECC tables ([codetables.de/QECC](https://www.codetables.de/QECC/), snapshot December 12, 2026, $n \le 100$).

| Local dimension $q$ | Open cells ($n \le 100$) | Tightened upper bounds | Of which $k = 0$ | Intervals closed (vs. table lower bound) |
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
- **Upper bounds only / no bibliographic priority claim**: Lean certifies only the upper-bound exclusions; the 6 closed intervals combine these certified upper bounds with the lower bounds displayed in the 2026-12-12 `codetables.de/QECC/` snapshot. Bush's parity obstruction and Rains's shadow bound are classical methods; improvements are reported relative to the 2026-12-12 snapshot without claiming exhaustive bibliographic priority.
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `QuditQEC.lean`, `QuditQEC/*.lean`). `Challenge.lean` (253 lines, 9.3 KiB) intentionally contains **90 deliberate `sorry` placeholders** as the Palomar audit surface.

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
