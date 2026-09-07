# SVI polynomial-sign certificate

A Lean 4 development and exact rational certificate for butterfly-freeness
of five-parameter raw SVI with nonnegative scale and strictly positive variance.

**[Read the paper](output/pdf/svi-certificate.pdf)** ·
[LaTeX source](paper/svi-certificate.tex) ·
[Proof audit](docs/completion-audit.md) ·
[Reproduce the figure](scripts/plot_paper_example.py)

![The two SVI implied-volatility smiles and their Breeden–Litzenberger candidate CDFs, with an upper-tail close-up](paper/figures/smiles-cdfs.png)

*Two smiles with $a=0.1$, $b=0.5$, $\rho=0$, $\sigma=0.2$, and $T=1$ year.
The blue solid curve has $m=0.5$ and is certified butterfly-free; the red
dashed curve has $m=1$ and is rejected. Both have positive variance and
admissible wing slopes. The right panel plots the candidate CDF
$F(e^k)=1+c'(e^k)$, following
[Breeden and Litzenberger (1978)](https://doi.org/10.1086/296025).
The inset shows the rejected curve exceeding 100% and then decreasing,
so it cannot be a probability CDF. The exact algebraic decisions appear
in Section 7 of the paper.*

The eight-page paper gives the mathematical proof and its correspondence
with the formal development. The [exact example calculations](scripts/paper_example.py)
and [plot checks](paper/numerics/plot_checks.json) are reproducible.

**Status: the full finite polynomial-sign certificate for the smooth,
positive-variance Durrleman condition is proved in Lean.** The final theorem is
`SVI.fullCertificateFormula_iff`: a fixed finite Boolean formula in signs of
five-variable polynomials is equivalent to the parameter domain, positive
variance at every finite strike, and `g(k) >= 0` for every real k. Repeated roots,
tangencies, constant polynomials, saturated wings, negative a, and rho = +/-1
are included. `SVI.fullCertificateFormula_iff_bsSmile_convex` connects the same
formula to convexity of MathFin's Black–Scholes call with SVI volatility
substituted strike by strike (spot, maturity and discount normalized to one).
See [the proof review](docs/proof-review.md).

**The zero-scale case is also proved.**
`SVI.extendedCertificateFormula_iff_bsSmile_convex` extends the finite formula
to all `sigma >= 0`. The `sigma = 0` branch uses two quadratic polynomial-sign
tests and proves convexity across the variance kink from the nonnegative
one-sided derivative jump. Strictly positive finite-strike variance is retained;
for this branch it is exactly `a > 0`.

## Checked results

- `SVI/Derivatives.lean`: the explicit slope and curvature are the actual
  first and second derivatives of raw SVI variance.
- `SVI/Reduction.lean`: rationalization, positive-parameter coverage of every
  strike, exact numerator identity, and global sign equivalence.
- `SVI/Polynomial.lean`: a genuine real polynomial, degree at most ten, and
  both wing coefficients.
- `SVI/CriticalPoints.lean`: nonnegativity on (0,infinity) iff positive leading
  coefficient, nonnegative constant term, and no negative critical value,
  for nonconstant polynomials; also the four-sign selector.
- `SVI/Assembly.lean`: the original SVI condition iff endpoint conditions and
  zero bad distinct critical points; the four finite Tarski-query count.
- `SVI/Matrices.lean`: the explicit denominator-free matrices and characteristic
  sign test, with symmetry and the exponent bound proved.

- `SVI/Admissibility.lean`, `SVI/PolynomialCertificate.lean`: exact polynomial
  variance gate and the critical-point criterion across all degree branches.
- `SVI/SignVariations.lean`, `SVI/MatrixSignature.lean`: exact Descartes for
  split polynomials, agreement with quadratic-form inertia, positive-scaling
  invariance, including singular matrices.
- `SVI/Denominators.lean`, `SVI/ClearedSignature.lean`: exact denominator
  clearing and signature preservation for all four SVI matrix weights.
- `SVI/Companion.lean`, `SVI/TraceForm.lean`, `SVI/TraceSignature.lean`:
  companion identification with multiplication in the full quotient,
  its characteristic polynomial, and the matrix-to-trace-signature bridge.
- `SVI/RealRootTrace.lean`, `SVI/RankOneSignature.lean`,
  `SVI/RealRootSignature.lean`: trace and signature of repeated real roots.
- `SVI/NilpotentSquareRoot.lean`, `SVI/ImaginaryTraceSignature.lean`,
  `SVI/QuadraticRootSignature.lean`: finite lifting of a square root of -1
  and zero signature for every power of a positive real quadratic.

- `SVI/ProductSignature.lean`, `SVI/QuotientProduct.lean`,
  `SVI/AssociatedTrace.lean`, `SVI/RealIrreducibles.lean`,
  `SVI/HermiteIdentity.lean`: general Hermite–Tarski assembly via coprime
  factorization, including repeated factors and degenerate trace forms.
- `SVI/MatrixCertificate.lean`: the four cleared matrices count exactly the
  forbidden critical points; the all-degree SVI determinant equivalence.
- `SVI/ParameterPolynomials.lean`: matrices and determinant coefficients
  constructed literally in the five-variable polynomial ring, with evaluation
  proved to recover the real matrices on each degree branch.
- `SVI/SignFormula.lean`, `SVI/SignatureProgram.lean`, `SVI/DegreeProgram.lean`,
  `SVI/FiniteCertificate.lean`, `SVI/DomainFormula.lean`: finite sign-only
  decision trees, compilation to AND/OR formulas, and the full-domain theorem.

- `SVI/BlackSmile.lean`, `SVI/CallConvexity.lean`,
  `SVI/BlackScholesBridge.lean`: Gaussian derivative identity, both directions
  of strike convexity, and identification with MathFin's existing `bsV` API.
- `SVI/QuadraticRay.lean`, `SVI/SigmaZeroCertificate.lean`: exact quadratic
  sign criteria on each zero-scale wing, including flat wings.
- `SVI/ConvexKink.lean`, `SVI/SigmaZeroDerivatives.lean`,
  `SVI/SigmaZeroConvexity.lean`: one-sided derivatives, the upward kink,
  and actual Black call convexity for zero scale.
- `SVI/ExtendedFormula.lean`: a literal finite polynomial-sign formula for
  the combined nonnegative-scale domain and its final financial equivalence.

No admitted proofs, custom axioms, or `native_decide`. The Boolean formula is
specified structurally; expanding its entire tree would be impractically large.
It contains no root, minimum, eigenvalue, or real-quantifier operation.

## Build and validate

This development uses [Raphael Coelho's MathFin library](https://arxiv.org/abs/2606.01356)
for the Black–Scholes pricing definition, normal CDF, and Gaussian derivative
results, together with Mathlib. The paper's formal-verification section
acknowledges these contributions explicitly.

```sh
lake build
lake env lean SVI/AxiomAudit.lean
python3 scripts/check_certificate.py
python3 scripts/paper_example.py
```

Lean and Mathlib are pinned to the versions used by sister project
AmericanConvexity. Mathlib and utility caches are shared through per-package
symlinks. MathFin has a local, unmodified copy under `.lake/packages/MathFin`,
so building its Gaussian/Black–Scholes modules writes only inside this workspace.
For an independent checkout, `lake update` and the normal Mathlib cache setup
can obtain the pinned dependencies. No AmericanConvexity theorem is imported.

The standard-library-only Python checker evaluates the four Hermite matrices
using rational arithmetic and characteristic coefficients. An independent
Sturm/squarefree-multiplicity criterion provides regression comparisons,
including tangencies, repeated critical points, flat smiles, negative a,
saturated wings, and rho = plus/minus one. It performs no floating point root
finding or minimization. It is a validation tool, not a formal proof.
