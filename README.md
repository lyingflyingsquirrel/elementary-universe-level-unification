# Elementary Universe-Level Unification Is Finitary

**Author:** Liam Dyer, Department of Mathematics and Applied Mathematics, Virginia Commonwealth University

This repository contains the preprint PDF and zero-dependency Lean 4 formal certificate for *Elementary universe-level unification is finitary: minimum unifier families over successor and maximum*.

## Contents

- **[`paper/uni_unification_preprint.pdf`](paper/uni_unification_preprint.pdf)** — 12-page preprint (SHA-256 `0a49b629b7c2477b42b0f60c1a290d24fbfe66287245586ec478117b5755e0e0`).
- **[`lean/`](lean/)** — Zero-dependency Lean 4.36.0 formalization (~4,067 lines across 8 Lean files, no Mathlib, no `sorry`, no `native_decide`, standard axioms only). See [`lean/README.md`](lean/README.md) for the full theorem-by-theorem correspondence table and explicit scope boundary.
- **[`artifacts/MaxSuccUnification-Lean4.zip`](artifacts/MaxSuccUnification-Lean4.zip)** — Clean release archive of `lean/` (SHA-256 `e84bb942fd2cc0028a23bebf802f463326d4ae7f611453a822af6c9299893129`).

## What Is Formally Certified in Lean 4

- **Lemma 2.1** (`MaxSuccUnification/NormalForm.lean`): Semantic normal form existence (`Term.equiv_ofNormalForm`) and uniqueness/monotonicity.
- **Lemma 2.2** (`MaxSuccUnification/GapCompression.lean`): Gap-compression decomposition with explicit $(N-1)K$ bound.
- **§2.5 & Theorem 3.1** (`MaxSuccUnification/UpperBound.lean`): Star-row column test, computable template family of size $\le (nK+1)^n$, and completeness.
- **Corollary 3.2 & Appendix C covering test** (`MaxSuccUnification/UpperBound.lean`): Computable covering test (`covers_iff_coversTest`), antisymmetry of template covering, computable minimum complete family (`minimumFamily`, `corollary_3_2_minimum_family`), and nonunitarity of $S(x) = y \vee z$.
- **Theorem 4.1** (`MaxSuccUnification/Cycles.lean`): Exact minimum complete family size $\mu(C_{n,K}) = |D|$ for all directed cycles (`theorem_4_1_cycle_minimum`), closed form $2|D| = (2K+1)(5K^2+5K+2)$ for $n=3$, and concrete counts $\mu(C_1)=18$, $\mu(C_2)=80$.
- **Proposition 6.1** (`MaxSuccUnification/Cycles.lean`): Universal $M_1(K) = K + 1$ (`proposition_6_1_upper`, `proposition_6_1_exact`).

*(Note: `lean/README.md` pins the earlier preprint revision `4970187`; `paper/uni_unification_preprint.pdf` reflects subsequent referee exposition revisions and bibliography cleanup with identical mathematical theorem statements.)*

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan) (which installs `leanprover/lean4:v4.36.0` automatically from `lean/lean-toolchain`):

```bash
cd lean
lake build
lake env lean VerifyAxioms.lean
lake env leanchecker MaxSuccUnification
```

All 17 exported theorems depend only on Lean's standard axioms (`propext`, `Quot.sound`, and where classical choice is used, `Classical.choice`).
