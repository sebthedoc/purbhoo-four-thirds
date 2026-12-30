> Priority note (30 December 2026). Answered earlier by others: J. Leake and A. Li, arXiv:2611.05228v1 (3 November 2026), Theorem 27, prove the constant 4/3 for random forests of any finite graph with any positive edge weights (Theorem 7 is the uniform case), which covers our bound, and I. Bolívar Centeno, doi:10.5281/zenodo.25341014 (17 December 2026), proves the smaller constant 76/75 for all edge weights and any two distinct edges. Our result (29 December 2026) came later and is weaker than the latter. It is not counted as solved here.

# Report: Purbhoo's Negative Correlation Strategy for Spanning Forests

## 1. Target and Status Check

- Paper: Kevin Purbhoo, "Negative correlation for spanning forests", arXiv:2612.21051v1 (math.PR, math.CO, submitted 13 Dec 2026).
- Source fetched: `ForestStable.tex` (2351 lines) from `https://arxiv.org/src/2612.21051v1`. The temporary PDF download was deleted after confirming the LaTeX source.
- Conjecture 1.1 (p. 1, verbatim):
  "Let e, f in E(G) be distinct edges, and consider the polynomial
  Delta_{ef} F_0(G; y) := partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) - F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y).
  We have Delta_{ef} F_0(G; y) >= 0 for all y >= 0.
  That is, when the polynomial Delta_{ef} F_0(G; y) is evaluated at any non-negative real values, the result is always a non-negative real number."
- Prior bounds:
  - Branden and Huh (2020): Theta = 2.
  - Purbhoo (arXiv:2612.21051v1, Theorem 1.3 / Example 8.1): Theta approx 1.6952 for non-adjacent edges; exact Theta = 1 for adjacent edges (Theorem 1.2).
  - J. Leake and A. Li, arXiv:2611.05228v1 (3 November 2026): 4/3 for any positive edge weights.
  - I. Bolívar Centeno, doi:10.5281/zenodo.25341014 (17 December 2026): 76/75.
- Status check (29 December 2026): No resolution of Conjecture 1.1 found on arXiv, Zenodo, Palomar, or GitHub. Related 2026 papers cover restricted cases only (`arXiv:2603.10738` for complete graphs, and Igor Kortchemski's Lean 4 formalized large-fugacity theorem). That search missed the two works listed above.

## 2. Main Result: Exact Elementary Bound Theta = 4/3

We obtain an exact, unconditional, finite certificate for Lemma 8.1 (`lem:approximate`) of `arXiv:2612.21051v1` with Theta = 4/3.

Theorem (following directly from Purbhoo's Lemma 5.1, Theorem 4.2, and Lemma 8.1):
For every finite graph G (loops and parallel edges allowed), every pair of distinct edges e, f in E(G), and all y >= 0,
(4/3) * partial_{y_e} F_0(G; y) * partial_{y_f} F_0(G; y) >= F_0(G; y) * partial_{y_e} partial_{y_f} F_0(G; y).
In particular, for a uniform random spanning forest K of G,
P[e in K and f in K] <= (4/3) * P[e in K] * P[f in K].

The adjacent case (Theta = 1 <= 4/3) is Purbhoo's Theorem 1.2. For non-adjacent edges e = {1, 2} and f = {3, 4} on S = {1, 2, 3, 4}, we give two distinct exact rational certificates.

### Certificate 1 (zero auxiliary variables, theta = (3/4, 1, 1, 1))

Define A(z_e, z_f) = z_e B_1 + z_f B_2 where
- B_1 = (1/2) (e_1 - e_2)(e_1 - e_2)^T,
- B_2 = (1/2) (e_3 - e_4)(e_3 - e_4)^T,
and let Psi : R[z_e, z_f] -> R[y_e, y_f] be variable renaming: Psi(P)(y_e, y_f) = P(y_e, y_f).

- Form (5.1): B_1 and B_2 are real symmetric, rank-one, positive-semidefinite matrices.
- Condition (II): Renaming z_e -> y_e, z_f -> y_f preserves stability trivially on all of C[z_e, z_f].
- Condition (I'): For any set partition pi of S, let u_pi = P_pi(e_1 - e_2) and v_pi = P_pi(e_3 - e_4), where P_pi sums coordinates in each block of pi. By the matrix determinant lemma / Cauchy-Binet,
  det(I + A[pi]) = 1 + (||u_pi||^2 / 2) y_e + (||v_pi||^2 / 2) y_f + ((||u_pi||^2 ||v_pi||^2 - (u_pi^T v_pi)^2) / 4) y_e y_f.
  - ||u_pi||^2 / 2 is 0 if 1 ~_pi 2 and 1 otherwise (matches the y_e coefficient of F_0(H/pi) on all 15 partitions).
  - ||v_pi||^2 / 2 is 0 if 3 ~_pi 4 and 1 otherwise (matches the y_f coefficient of F_0(H/pi) on all 15 partitions).
  - The constant term is 1 (matches the constant term of F_0(H/pi) on all 15 partitions).
  - When 1 !~_pi 2 and 3 !~_pi 4, the inner product u_pi^T v_pi has magnitude 0, 1, or 2 according to whether {b(1), b(2)} and {b(3), b(4)} share 0, 1, or 2 blocks, giving y_e y_f coefficient 1, 3/4, or 0 respectively.
  - Thus det(I + A[pi]) <=_{ef} (3/4, 1, 1, 1) * F_0(H/pi; y_e, y_f) for all 15 set partitions pi.
  - Note: this agrees exactly with F_0(H/pi; y_e, y_f) on 11 of 15 partitions and falls short by 1/4 only on the y_e y_f coefficient of {1,23,4}, {1,24,3}, {13,2,4}, {14,2,3}.

By Lemma 8.1 (`lem:approximate`), this yields Theta = (1 * 1) / ((3/4) * 1) = 4/3.

### Certificate 2 (two auxiliary variables, theta = (1, 1, 1, 3/4))

For any t in [0, 1], let
A(z_e, z_f, z_1, z_2, z_3) = z_e B_e + z_f B_f + z_1 v_1 v_1^T + z_2 (t e_2 e_2^T) + z_3 ((1 - t) e_3 e_3^T),
with B_e = (e_1 - e_2)(e_1 - e_2)^T, B_f = (e_3 - e_4)(e_3 - e_4)^T, v_1 = (0, 1, 1, 0)^T, and define
Psi(P) = (1/4) * (partial_{z_1} P)|_{z_e = y_e, z_f = y_f, z_2 = 1, z_3 = 1}.
- Form (5.1): All coefficient matrices are real, rank-one, positive-semidefinite (for t = 0, z_2 is omitted).
- Condition (II): Partial differentiation with respect to z_1 preserves stability, and evaluation at non-negative real constants z_2 = z_3 = 1 preserves stability (by Hurwitz's theorem).
- Condition (I'): Verified exactly for all 15 partitions with theta = (1, 1, 1, 3/4), giving Theta = 4/3. It matches the y_e and y_f coefficients identically on all 15 partitions, gives y_e y_f coefficient 5/4 on {1,2,3,4} and 1 on the four 1-shared-block partitions, and has constant term 1 when 2 ~_pi 3 and 3/4 when 2 !~_pi 3.

(Taking t = 1/2 makes Certificate 2 symmetric between e and f; taking t = 0 uses only one constant variable z_3 = 1.)

## 3. Verification Performed

1. Exact rational verification of both Certificate 1 and Certificate 2 (for t = 0 and t = 1/2) on all 15 set partitions: `verify_four_thirds.py` (uses Python `fractions.Fraction`).
2. End-to-end exact rational graph verification of Certificate 2 on C_4, K_4, weighted K_4, K_4 with parallel edges and a loop, K_5, and K_{3,3}, checking both condition (I') and stability (bc - ad >= 0) of Psi F_{02}(H_bar; A(z); y).
3. Direct matrix-determinant check of Purbhoo's formula F_{02}(H_bar; (1/2) y_e B_e + (1/2) y_f B_f; y) = Phi_{H_bar} det(I + A + L(H_bar; x) + D(H_bar; x))|_{x=y} on weighted C_4 ([2, 3]) and weighted K_4 ([1, 2, 3, 4]): matched forest sums to 15 decimal places.
4. Randomized check of Certificate 1 on 100 random weighted graphs (4 to 6 vertices, loops and parallel edges allowed): min(bc - ad) >= 0 and max(AD/BC) <= 1.000000.
5. Reproduction of Purbhoo's Example 8.1 (`m = 2`): reproduced Theta = 1.6952093041, and observed that Example 8.1 is a numerical perturbation of the elementary operator
   Psi(P) = alpha * partial_{z_1} partial_{z_0} (hom_4 P)|_{z_e=y_e, z_f=y_f, z_0=r, z_2=s}
   with r approx 0.6186, s approx 1.2637.
6. Sanity check of Conjecture 1.1 on K_4, K_{3,3}, and K_5 with random edge weights spanning 4 orders of magnitude: no counterexample found.

## 4. Exploration Below 4/3 and Obstructions

We tested broader exact-stability-preserver families in Python:
- d_{z_1} with C = 0 on 4x4: optimal real vector v_1 = (2, 0, 1, 0)^T gives Theta = 9/5 = 1.8; optimal complex vector v_1 = (1, 0, e^{i pi/3}, 0)^T gives Theta = 3/2 = 1.5.
- d_{z_1} with general PSD C (ranks 0 to 4, real and complex) on 4x4: minimum found was Theta = 4/3 (achieved by Certificate 2).
- d_{z_1} on 5x5 (one isolated vertex, Remark 8.4) with rank(C) = 0, 1, 2: minimum found was again Theta = 4/3.
- d_{z_1} d_{z_0} hom_{d_max} |_{z_0=r, t=1} with general PSD C: gave Theta approx 1.60 for d_max = 4 and Theta approx 1.455 for d_max = 5, converging toward 4/3 as d_max grows.
- Certificate 1 is sharp within the two-variable family A(z_e, z_f) = b_e z_e B_e + b_f z_f B_f with Psi(P) = P|_{z_e=y_e, z_f=y_f}, since scaling b_e, b_f cancels in Theta.

## 5. Open Next Step and Lean 4 Potential

- Certificate 1 is short and well-suited for Lean 4 formalization. The 15-partition rational certificates (Certificates 1 and 2), partition completeness, rank-1 PSD form, and Lemma 8.1 algebraic step are formalized in `lean/PurbhooFourThirds.lean` (zero `sorry`, zero `admit`, zero `native_decide`, zero extra axioms); Purbhoo's matrix-forest decomposition (Theorem 4.2) and stability lemma (Lemma 5.1) remain the unformalized prerequisites from `arXiv:2612.21051v1`.
- The constant 76/75 of Bolívar Centeno is already below 4/3. Whether Lemma 6.1 alone can go below 4/3 was not settled here. Our experiments show that pure partial-derivative-and-evaluation maps with rank-1-plus-PSD-constant matrices hit a barrier at 4/3; beating 4/3 appears to require genuinely non-trivial higher-degree or Lorentzian-symbol stability preservers Psi that map the 1-shared-block partitions closer to 1 + y_e + y_f + y_e y_f without increasing the y_e and y_f coefficients.
- Note on scope: this report documents a certificate for the bound (Theta = 4/3) derived inside Purbhoo's published framework (`arXiv:2612.21051v1`).
