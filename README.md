> Priority note (30 December 2026). Answered earlier by others: J. Leake and A. Li, arXiv:2611.05228v1 (3 November 2026), Theorem 27, prove the constant 4/3 for random forests of any finite graph with any positive edge weights (Theorem 7 is the uniform case), which covers our bound, and I. Bolívar Centeno, doi:10.5281/zenodo.25341014 (17 December 2026), proves the smaller constant 76/75 for all edge weights and any two distinct edges. Our result (29 December 2026) came later and is weaker than the latter. It is not counted as solved here.

# An Exact 4/3 Negative Correlation Bound for Spanning Forests

This repository contains an exact, unconditional finite certificate establishing the bound Theta = 4/3 in Kevin Purbhoo's negative correlation framework for spanning forests (arXiv:2612.21051v1, Lemma 8.1).

## Main Result

For every finite graph G (loops and parallel edges allowed), every pair of distinct edges e and f in E(G), and all non-negative edge weights y >= 0,

    (4/3) * partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) >= F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y).

In particular, for a uniform random spanning forest K of G,

    P[e in K and f in K] <= (4/3) * P[e in K] * P[f in K].

The adjacent case (Theta = 1 <= 4/3) is Theorem 1.2 of arXiv:2612.21051v1. For non-adjacent edges, PROOF.md gives two exact rational certificates satisfying Theorem 4.2, Lemma 5.1, Lemma 6.1, and Lemma 8.1 of arXiv:2612.21051v1:

- Certificate 1: zero auxiliary variables, theta = (3/4, 1, 1, 1), variable-renaming map Psi(P)(y_e, y_f) = P(y_e, y_f), giving Theta = 4/3.
- Certificate 2: auxiliary variables with parameter t in [0, 1], theta = (1, 1, 1, 3/4), giving Theta = 4/3.

## Contents

- PROOF.md: full mathematical report and derivation of Certificates 1 and 2.
- GATE.md: independent audit against the LaTeX source of arXiv:2612.21051v1 (verdict: PASS).
- verify_four_thirds.py: exact rational verification script (Python 3 standard library only, using fractions.Fraction).
- lean/PurbhooFourThirds.lean: pure Lean 4 (v4.36.0, no Mathlib) formalization of the finite cleared-integer certificates, partition completeness, rank-1 PSD form, and Lemma 8.1 implication, with zero sorry, admit, native_decide, or extra axioms.
- lean/README.md: summary of Lean theorems, compile command, and #print axioms output.
- CITATION.cff: citation metadata.
- .zenodo.json: Zenodo archive metadata.
- LICENSE: Apache License, Version 2.0.
- SHA256SUMS.txt: SHA-256 checksums for repository files.

## Verification

Run the exact rational verifier:

    python3 verify_four_thirds.py

Verify file integrity:

    shasum -a 256 -c SHA256SUMS.txt

The Lean 4 file compiles with standalone Lean 4 v4.36.0 (no Mathlib or Lake project required):

    lean lean/PurbhooFourThirds.lean

## Source Paper

Kevin Purbhoo, "Negative correlation for spanning forests", arXiv:2612.21051v1 (math.PR, math.CO, submitted 13 December 2026).

## Author and License

Author: Sebastian Sonntag, Tampere University.
License: Apache-2.0. See LICENSE for full terms.
