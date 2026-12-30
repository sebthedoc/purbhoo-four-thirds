> Priority note (30 December 2026). Answered earlier by others: J. Leake and A. Li, arXiv:2611.05228v1 (3 November 2026), Theorem 27, prove the constant 4/3 for random forests of any finite graph with any positive edge weights (Theorem 7 is the uniform case), which covers our bound, and I. Bolívar Centeno, doi:10.5281/zenodo.25341014 (17 December 2026), proves the smaller constant 76/75 for all edge weights and any two distinct edges. Our result (29 December 2026) came later and is weaker than the latter. It is not counted as solved here.

# Gate Review: Purbhoo Spanning Forest Bound (Theta = 4/3)

Target reviewed:
- `PROOF.md`
- `verify_four_thirds.py`
- Source paper: Kevin Purbhoo, "Negative correlation for spanning forests", arXiv:2612.21051v1 (`ForestStable.tex`, 2351 lines, submitted 13 Dec 2026)

Verdict: PASS

## 1. Summary

Both Certificate 1 (zero auxiliary variables, `theta = (3/4, 1, 1, 1)`) and Certificate 2 (two auxiliary variables, `theta = (1, 1, 1, 3/4)`) satisfy every hypothesis of Purbhoo's published framework in arXiv:2612.21051v1 without exception, yielding the unconditional bound

`(4/3) * partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) >= F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y)`

for every finite graph G (loops and parallel edges allowed), every pair of distinct edges e, f in E(G), and all y >= 0, and in particular `P[e in K and f in K] <= (4/3) P[e in K] P[f in K]` for a uniform random spanning forest K of G.

No sign error, factor-of-2 error, missing hypothesis, or invalid invocation of Theorem 4.2, Lemma 5.1, Lemma 6.1, or Lemma 8.1 was found.

## 2. Verbatim Audit Against ForestStable.tex

1. Definition of `F_0(G; y)` (Section 1, lines 167-170; Section 3, lines 663-666):
   `F_0(G; y) = sum_{K in F_0(G)} prod_{e in E(K)} y_e`, multiaffine in edge variables y. Loops do not appear in any spanning forest and contribute 0 to the Laplacian `L(G; x)` (lines 860-863).

2. Theorem 4.2 (`thm:matrix-forest`, lines 1223-1231):
   `F_{02}(Hbar; A; y) = sum_pi det(I + A[pi]) F_pi(Hbar; y)`, where `A[pi]_{alpha, beta} = sum_{a in alpha} sum_{b in beta} A_{ab}` (lines 1212-1216).
   Checked directly against the matrix-determinant formula eq. (3.7) (`eq:F02`, lines 942-944):
   `F_{02}(Hbar; A; y) = Phi_{Hbar} det(I + A + L(Hbar; x) + D(Hbar; x))|_{x = y}`
   in an independent exact rational script on `C_4`, weighted `C_4` (edge weights 1000 and 1/1000), `K_4`, weighted `K_4` with parallel edges and loops, bridge/parallel copy graph, `P_4`, heavy 2-edge cut, `K_{2,4}`, `K_{3,3}`, and `K_5`. Every evaluation matched exactly.

3. Form (5.1) (`eq:Aform`, lines 1463-1470):
   Requires `A(z) = sum_{i=1}^m z_i B_i` where `B_1, ..., B_m` are rank-one positive-semidefinite Hermitian matrices.
   - Certificate 1: `A(z_e, z_f) = z_e B_1 + z_f B_2` with `B_1 = (1/2)(e_1 - e_2)(e_1 - e_2)^T` and `B_2 = (1/2)(e_3 - e_4)(e_3 - e_4)^T`. Both are real symmetric, rank-one, PSD, Hermitian, and also trace-1 (i.e. `v_i v_i^T` for unit vectors `v_1 = (1/sqrt(2), -1/sqrt(2), 0, 0)^T`, `v_2 = (0, 0, 1/sqrt(2), -1/sqrt(2))^T`). Satisfies (5.1) and the unit-vector convention of Section 8.
   - Certificate 2: `A(z_e, z_f, z_1, z_2, z_3) = z_e B_e + z_f B_f + z_1 v_1 v_1^T + z_2 (t e_2 e_2^T) + z_3 ((1-t) e_3 e_3^T)` for `t in [0, 1]`. All active coefficient matrices are real symmetric, rank-one, PSD, Hermitian (omitting `z_2` at `t=0` and `z_3` at `t=1`). Satisfies (5.1).

4. Lemma 5.1 (`lem:forest-stable`, lines 1472-1478) and stability of `F_{02}`:
   For any `y >= 0`, `F_{02}(Hbar; A(z); y)` lies in `S^{MA}_{>=0}[z]` (multiaffine, stable in `z`, non-negative real coefficients). Note that in `F_{02}(Hbar; A(z); y)`, the variables `y_e` and `y_f` do not appear because `E(Hbar) = E(G) \ {e, f}`.
   Proof audited: relies on `det(I + A(z) + L(Hbar; x) + D(Hbar; x))` being stable and multiaffine (Borcea-Branden [BB0, Prop. 2.4]), each `Phi_g` preserving stability for `y_g >= 0` (`prop:stability-preserver`, `cor:forest-stable`, lines 1487-1528), and real evaluation `x = y` preserving stability. No hidden hypothesis violated.

5. Lemma 6.1 (`lem:strategy`, lines 1649-1657) condition (II):
   Requires `Psi` restricted to `R^{MA}[z] intersect R_{>=0}[z] intersect R[z]_{<=d}` (here `d = |S| = 4`) to be a stability preserver into `R[y_e, y_f]`.
   - Certificate 1: `Psi(P)(y_e, y_f) = P(y_e, y_f)` (variable renaming). Preserves stability trivially on all of `C[z_e, z_f]`.
   - Certificate 2: `Psi(P) = (1/4) (partial_{z_1} P)|_{z_e=y_e, z_f=y_f, z_2=1, z_3=1}`. Partial differentiation with respect to `z_1`, evaluation at non-negative real constants `z_2 = z_3 = 1`, positive scaling by `1/4`, and variable renaming all preserve stability.
   Condition (II) holds unconditionally for both certificates.

6. Lemma 8.1 (`lem:approximate`, lines 1944-1961) condition (I') and `Theta` formula:
   Requires `theta = (theta_{ef}, theta_e, theta_f, theta_{empty}) in R_+^4` with `theta_{ef}, theta_{empty} <= 1` and `theta_e, theta_f >= 1`, and for every set partition `pi` of `S = {1, 2, 3, 4}`,
   `Psi det(I + A[pi]) <=_{ef} theta * F_0(H/pi; y)`,
   meaning `a >= theta_{ef} a'`, `b <= theta_e b'`, `c <= theta_f c'`, `d >= theta_{empty} d'`.
   The conclusion is
   `(theta_e theta_f) / (theta_{ef} theta_{empty}) * partial_{y_e} F_0 * partial_{y_f} F_0 >= F_0 * partial_{y_e} partial_{y_f} F_0`.
   - Certificate 1: `theta = (3/4, 1, 1, 1)`. All bounds on `theta` hold. On all 15 set partitions:
     - 11 partitions match `F_0(H/pi; y)` identically (`{1234}`, `{12,34}`, `{12,3,4}`, `{123,4}`, `{124,3}`, `{1,2,34}`, `{1,234}`, `{134,2}`, `{13,24}`, `{14,23}`, `{1,2,3,4}`).
     - The 4 single-shared-block partitions (`{1,23,4}`, `{1,24,3}`, `{13,2,4}`, `{14,2,3}`) give `det(I + A[pi]) = 1 + y_e + y_f + (3/4) y_e y_f`, versus `F_0(H/pi) = 1 + y_e + y_f + y_e y_f`, since `||u_pi||^2 = ||v_pi||^2 = 2` and `|u_pi^T v_pi| = 1`, giving `(||u_pi||^2 ||v_pi||^2 - (u_pi^T v_pi)^2)/4 = (4 - 1)/4 = 3/4`.
     - Thus `a >= (3/4) a'`, `b = b'`, `c = c'`, `d = d'` on all 15 partitions, and `Theta = (1 * 1) / ((3/4) * 1) = 4/3`.
   - Certificate 2: `theta = (1, 1, 1, 3/4)`. All bounds on `theta` hold. Verified exactly for `t = 0` and `t = 1/2` (and `t = 1` follows by `e <-> f` symmetry). `Theta = (1 * 1) / (1 * (3/4)) = 4/3`.

7. Edge-case coverage:
   - Loop edge: `partial_{y_e} F_0 = 0`, inequality holds trivially (`0 >= 0`).
   - Adjacent or parallel edges `e, f`: covered by Theorem 1.2 (`thm:adjacent`, lines 286-290), giving `Theta = 1 <= 4/3`.
   - Non-adjacent edges `e, f`: covered by Certificate 1 (and independently Certificate 2).

8. Why Purbhoo obtained 1.6952 instead of 4/3:
   In Section 8 (`ex:m2`, lines 2070-2131), Purbhoo fixed `b_e = b_f = 1` with `m = 2` auxiliary unit vectors `v_1, v_2` and a non-trivial degree-4 Lorentzian symbol optimization for `psi`. He did not test the degenerate zero-auxiliary-variable case (`m = 0`, `Psi = id`, `b_e = b_f = 1/2`), which directly yields `Theta = 4/3`. Note also that for a generic non-graphic non-negative vector `F_pi` (e.g., weight 1 on `{1,23,4}` and weight 1 on `{12,34}`), Certificate 1 gives `bc - ad = 1 - 3/2 = -1/2 < 0` and `F_0` gives `AD/(BC) = 2 > 4/3`; thus the stability of `F_{02}` from Lemma 5.1 is genuinely essential and non-trivial.

## 3. Independent Verification Executed

1. Ran `python3 verify_four_thirds.py`: exit 0, exact rational pass for Certificate 1 and Certificate 2 (`t = 0`, `t = 1/2`) on all 15 partitions.
2. Wrote and ran an independent exact rational verification script (temporary file, deleted after review):
   - Directly evaluated `Phi_{Hbar} det(I + A + L(Hbar; x) + D(Hbar; x))|_{x = y}` without invoking Theorem 4.2, and cross-checked exact equality with `sum_pi det(I + A[pi]) F_pi(Hbar; y)` on `C_4`, extreme-weighted `C_4`, `K_4`, weighted `K_4` with parallel edges and loops, bridge/parallel copy graph, `P_4`, heavy 2-edge cut, `K_{2,4}`, `K_{3,3}`, and `K_5`.
   - Independently enumerated spanning forests by brute force to obtain exact `F_0(G; y) = A y_e y_f + B y_e + C y_f + D`.
   - Confirmed `a >= (3/4) A`, `b <= B`, `c <= C`, `d >= D`, `bc - ad >= 0`, and `AD/(BC) <= 1` on all 10 named graphs (exact) and on 500 random weighted graphs (4 to 6 vertices, loops and parallel edges allowed, weights spanning 6 orders of magnitude; `max AD/(BC) = 1.00000000`, `min (bc - ad)/d^2 = 0.00000000`).

## 4. Minor Observations (Non-Blocking)

- `PROOF.md` Section 2 mentions Certificate 2 "for any t in [0, 1]" while `verify_four_thirds.py` explicitly verifies `t = 0` and `t = 1/2` (and `t = 1` follows by symmetry). For Lean 4 formalization, Certificate 1 is strictly simpler (zero auxiliary variables, 15 elementary rational checks).
- Downloaded arXiv files (`src.tar.gz`, `ForestStable.tex`) were stored in a temporary directory and deleted after review.
