# Max–Successor Unification: Lean 4 Certificate

Zero-dependency Lean 4 (`leanprover/lean4:v4.36.0`) formalization of the main theorems of *Universe-level unification is finitary: minimum unifier families over successor and maximum*.

* **Target manuscript**: `../paper/main.tex` at commit `4970187e0452cae3c958fa70ce3f81fa103973ae` (SHA-256 `58dc448e536a42f72ab68fc6c298f0cc218f5ad34e1169b5dc5e31ce03a6ae59`).

## Certified Results

| Paper Reference | Lean Theorem(s) | Module |
| :--- | :--- | :--- |
| §2.1–§2.2 Syntax, equivalence, unifiers, covering, complete & minimum complete families | `Term`, `Term.eval`, `Term.Equiv`, `IsUnifier`, `Covers`, `IsCompleteFamily`, `IsMinimumCompleteFamily`, `AllZeroBound` | `MaxSuccUnification/Defs.lean` |
| Lemma 2.1 (Normal Form: existence, bounds, comparison, uniqueness) | `MaxSucc.Term.equiv_ofNormalForm`, `MaxSucc.Term.offset_le_constVal`, `MaxSucc.Term.le_iff_normalForm`, `MaxSucc.Term.equiv_iff_normalForm` | `MaxSuccUnification/NormalForm.lean` |
| Lemma 2.2 (Gap Compression) & §2.5 Column Test | `MaxSucc.gap_compression`, `MaxSucc.isSolution_iff_solvesQ`, `MaxSucc.isUnifier_iff_solvesQ` | `MaxSuccUnification/GapCompression.lean` |
| Theorem 3.1 (Computable Complete Family $\le (nK+1)^n$, without needing $n\ge1$ or solvability) | `MaxSucc.theorem_3_1_upper_bound` | `MaxSuccUnification/UpperBound.lean` |
| Appendix C Covering Test & Corollary 3.2 (Computable Minimum Complete Family + Nonunitarity) | `MaxSucc.covers_iff_coversTest`, `MaxSucc.corollary_3_2_minimum_family`, `MaxSucc.solvable_systemP1`, `MaxSucc.nonunitary_P1` | `MaxSuccUnification/UpperBound.lean` |
| Theorem 4.1 (Exact Cycle Minimality $\mu(C_{n,K})=|D|$ for all $n\ge1, K\ge0$ & exact $n=3$ count) | `MaxSucc.theorem_4_1_cycle_minimum`, `MaxSucc.theorem_4_1_three_cycle_count`, `MaxSucc.three_cycle_K1`, `MaxSucc.three_cycle_K2` | `MaxSuccUnification/Cycles.lean` |
| Proposition 6.1 ($M_1(K) = K + 1$: universal $r\le1$ upper bound + exact attainment on $\{x \le K\}$) | `MaxSucc.proposition_6_1_upper`, `MaxSucc.proposition_6_1_lower`, `MaxSucc.proposition_6_1_exact` | `MaxSuccUnification/Cycles.lean` |

## Explicitly Not Formalized

The following parts of `main.tex` are outside the scope of this certificate:
* The remark in §3 that height $nK$ is sharp (`main.tex` line 169) and the explicit $M_n(0)=1$ lower bound.
* Theorem 5.1 (asymptotic worst-case growth $M_n(K) = \Theta_n(K^n)$ and $\log M_n(K) \sim n\log n$).
* The computed $M_2(K)$ table and Conjecture 6.2 (staircase extremality).
* Appendix B (Ehrhart polynomials, alcoved polytope volumes, Proposition B.1).
* Appendix C's 96,787-signature exhaustive enumeration for $M_3(1) = 18$ (covered by the three independent Python/C++ checkers in `../paper/computation/`; the abstract template covering test used by Appendix C and Corollary 3.2 *is* certified via `covers_iff_coversTest`).
* Appendix D ($\mu(P_1) = 3$ and $\mu(\Gamma) = 13$).

## Verify Locally

```sh
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker MaxSuccUnification
```

Only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`) are used; there are no `sorry`s, custom axioms, `native_decide` calls, `unsafe`/`partial` escapes, or external dependencies.
