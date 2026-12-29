# Lean 4 Formalization: Theta = 4/3 Certificates (Purbhoo Forests)

Pure Lean 4 (`leanprover/lean4:v4.36.0`, no Mathlib) formalization of the finite
cleared-integer certificates for the Theta = 4/3 negative correlation bound on
spanning forests (`arXiv:2612.21051v1`, Lemma 8.1, Problem 283 / v53.219).

Source file: [PurbhooFourThirds.lean](PurbhooFourThirds.lean)

## What is proved

1. **Partition completeness (`allParts_length`, `allParts_nodup`, `allParts_complete_bool`)**:
   All 64 boolean 6-tuples on pairs of `{0,1,2,3}` satisfying transitivity map
   to one of the 15 canonical restricted growth strings in `allParts`.
2. **Certificate 1 (`cert1_matches_cauchy_binet`, `cert1_all_15_pass`, `cert1_exact_on_11_quarter_short_on_4`)**:
   Zero auxiliary variables, `theta = (3/4, 1, 1, 1)`. Uses exact recursive
   Laplace expansion over `Int` on `2 I + y_e c_e c_e^T + y_f c_f c_f^T` (clearing
   `1/2` by `2^k`) to verify Condition (I'), stability `b c >= a d`, agreement
   with the Cauchy-Binet / matrix-determinant-lemma closed form, and exactness
   on 11 of 15 partitions (short by `1/4` only on `{1,23,4}`, `{1,24,3}`,
   `{13,2,4}`, `{14,2,3}`).
3. **Certificate 2 (`cert2_t0_all_15_pass`, `cert2_half_all_15_pass`, `cert2_t0_eq_half_all_15`)**:
   Auxiliary variables, `theta = (1, 1, 1, 3/4)`. Verifies exact Laplace
   determinants `det(M_1) - det(M_0)` on all 15 partitions for both `t = 0`
   (pure integer matrices, cleared by `4`) and `t = 1/2` (cleared by `4 * 2^k`),
   plus exact agreement between `t = 0` and `t = 1/2`.
4. **Rank-1 PSD form (`rank1_psd`, `cert_matrices_psd`)**:
   Proves `0 <= x^T (v v^T) x` over `Int` for all `v, x : Vec4`, including all
   five coefficient generators `vecE`, `vecF`, `vec1`, `vecU2`, `vecU3`.
5. **Ratio and Lemma 8.1 step (`cert1_theta_is_four_thirds`, `cert2_theta_is_four_thirds`, `lemma81_cert1_bound`, `lemma81_cert2_bound`, `adjacent_implies_four_thirds`)**:
   Proves the cross-multiplied ratio `Theta = 4/3` for both certificates and
   the cleared-integer implication `3 * (fa * fd) <= 4 * (fb * fc)`.

## Compilation

Command:

```sh
sh wave216-open-problem/lean_slot.sh /Users/sebastiansonntag/Tutkimus/Julkaisut/fama/swarm6/purbhoo-forests/lean/PurbhooFourThirds.lean
```

Exit code: `0`

No new `.lake` copy was created, and `~/Code/fama/main` was not edited.
Zero `sorry`, zero `admit`, zero `native_decide`, zero extra axioms.

## `#print axioms` output

```text
'PurbhooFourThirds.allParts_complete_bool' depends on axioms: [propext]
'PurbhooFourThirds.cert1_matches_cauchy_binet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PurbhooFourThirds.cert1_all_15_pass' depends on axioms: [propext]
'PurbhooFourThirds.cert1_exact_on_11_quarter_short_on_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PurbhooFourThirds.cert2_t0_all_15_pass' depends on axioms: [propext]
'PurbhooFourThirds.cert2_half_all_15_pass' depends on axioms: [propext]
'PurbhooFourThirds.cert2_t0_eq_half_all_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'PurbhooFourThirds.rank1_psd' depends on axioms: [propext]
'PurbhooFourThirds.cert_matrices_psd' depends on axioms: [propext]
'PurbhooFourThirds.cert1_theta_is_four_thirds' does not depend on any axioms
'PurbhooFourThirds.cert2_theta_is_four_thirds' does not depend on any axioms
'PurbhooFourThirds.lemma81_cert1_bound' depends on axioms: [propext]
'PurbhooFourThirds.lemma81_cert2_bound' depends on axioms: [propext]
'PurbhooFourThirds.adjacent_implies_four_thirds' depends on axioms: [propext]
```
