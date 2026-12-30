# Fettes–Kramer–Radziszowski bound

Every four-coloring of the edges of the complete graph on 62 vertices contains a monochromatic triangle. The proof includes the critical three-colorings, the local compatibility checks and Kramer’s global argument. The finite certificates are verified in the Lean kernel. See [Fettes, Kramer and Radziszowski](https://combinatorialpress.com/article/ars/Volume%20072/volume-72-paper-5.pdf) and the proof guide in Early/Ramsey62.lean.

## Statements

| Import `RamseyFour` | Original declaration |
| --- | --- |
| `RamseyFour.bound` | `Early.Ramsey.FKR.ramsey62` |
| `RamseyFour.no_coloring` | `Early.Ramsey.FKR.no_host` |
| `RamseyFour.extension` | `Early.Ramsey.FKR.k15` |
| `RamseyFour.classification` | `Early.Ramsey.FKR.k16` |

## Verification

Use the pinned Lean toolchain and mathlib from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit prints the statements and checks every local declaration for unexpected axioms. [Audit.txt](Audit.txt) records the local check. The source modules are extracted from the Combinatorics project.
