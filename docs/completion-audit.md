# Completion audit

## Extension to zero scale (2026-09-06)

The latest full-domain theorem is
`SVI.extendedCertificateFormula_iff_bsSmile_convex` in
`SVI/ExtendedFormula.lean`. It characterizes all `sigma >= 0`, `b >= 0`,
`1-rho^2 >= 0`, strictly positive finite-strike variance, and convexity of
the actual Black call by a finite Boolean formula of parameter-polynomial signs.

For zero scale, variance positivity is equivalent to `a > 0`.
`SigmaZeroCertificate.lean` proves the two quadratic ray tests;
`SigmaZeroDerivatives.lean` proves the one-sided derivatives and positivity gate;
`SigmaZeroConvexity.lean` proves the upward derivative jump and joins the
convex wings using `ConvexKink.lean`. `QuadraticRay.lean` supplies the generic
quadratic criterion. The zero-scale branch does not evaluate the smooth
Durrleman expression at the kink as a substitute for the jump condition.

Validation: the combined `lake build` passed (8703 jobs); all 57 audited
results use only standard axioms; all 43 local Lean files are free of
admitted proofs, custom axioms, and `native_decide`. Logs are
`tmp/verification/sigma-zero-build.log` and `sigma-zero-axioms.log`.
The existing 120 Hermite/Sturm comparisons, five direct count cases, and
eight wing checks pass. The paper's accepted and rejected examples were
reproduced by `scripts/paper_example.py`, including the exact negative-density
witness and an independent Sturm check. The revised eight-page paper includes
the zero-scale theorem, dedicated formal-verification section, author footnote,
and forthcoming repository citation. All pages were rendered and inspected.

## Original smooth-domain audit

The requested result is the explicit finite polynomial-sign characterization
of the smooth, strictly positive finite-strike SVI domain satisfying the
Durrleman condition, together with its call-convexity interpretation. The
proof supplied in the conversation is the specification; the exploratory
Fukasawa/SSVI/SOS route in issue 174 is not needed by this determinant proof.

| Requirement | Authoritative Lean evidence |
| --- | --- |
| Correct SVI function and actual first/second derivatives | `variance_hasDerivAt`, `slope_hasDerivAt`, `durrleman_eq_derivatives` |
| Exact variance gate, including negative a and rho = +/-1 | `varianceGate_iff` |
| Positive rational parametrization covers every real strike | `strike_surjective`, `durrleman_nonneg_iff` |
| Exact degree-ten polynomial and wing coefficients | `eval_polynomial`, `degree_le_ten`, `coeff_zero`, `coeff_ten` |
| Global positivity iff endpoint signs and no negative positive critical value | `polynomial_nonneg_criterion`, `criticalCertificate_iff` |
| Four sign queries count distinct forbidden critical points | `four_query_count`, `badCriticalCount_eq_zero_iff` |
| Hermite identity without squarefreeness | `weightedTraceForm_signature`, `hermite_signature` |
| Repeated real roots and repeated conjugate pairs | `weightedTraceForm_realRoot_signature`, `weightedTraceForm_quadratic_signature` |
| Coprime quotient decomposition and signature additivity | `weightedTraceForm_prod_equivalent`, `formSignature_prod` |
| Denominator clearing with fixed positive power 38 | `clearedHermite_eq_smul`, `clearedHermite_signature`, `certificateMatrix_signature` |
| Signatures obtained from characteristic coefficient signs | `signVariations_eq_pos_roots`, `signatureTest_eq_matrixSignature` |
| Exact four-matrix count and all degree branches | `matrixCountFour_eq`, `svi_matrixCertificate_iff` |
| Entries and determinant coefficients are parameter polynomials | `universalMatrices_eval`, `determinantCoefficient_eval` |
| Literal finite Boolean formula, not a future elimination procedure | `SignProgram.eval_toFormula`, `certificateProgram_eval`, `fullCertificateFormula_iff` |
| Actual Black call derivatives and density sign | `logBlackCall_hasDerivAt`, `blackDelta_hasDerivAt`, `blackCall_deriv2`, `strikeDensity_nonneg_iff` |
| Both directions of call-price convexity | `blackCall_convex_iff` |
| Identification with existing MathFin Black-Scholes function | `blackCall_eq_bsSmile`, `bsSmile_convex_iff` |
| Final full-domain financial theorem | `fullCertificateFormula_iff_bsSmile_convex` |

The final predicate has no root, minimum, eigenvalue, or real-quantifier
primitive: `SignFormula` has only Boolean constants, polynomial sign atoms,
AND, and OR. Its finite tree is specified structurally, not printed in full.
The generic branch uses four 9-by-9 matrices. The program retains redundant
leading signs and the signed-copy coefficient lists for Q(-X); it does not
claim a minimal number of queries or an efficient expansion.

Theorem scope is sigma > 0 and strictly positive variance at every finite
strike. It proves convexity, not a separate tail normalization or absence of
an atom at zero. No strict wing conditions are added. No novelty, minimal
inequality list, sigma = 0 treatment, or general maturity-surface/calendar
arbitrage result is claimed.

## Validation

- `lake build` builds the entire umbrella library, including the financial bridge.
- `lake env lean SVI/AxiomAudit.lean` prints dependencies of the final theorem and its spine.
- `rg -n '\bsorry\b|^axiom\b|native_decide' SVI --glob '*.lean'` checks local proof sources.
- `python3 scripts/check_certificate.py` independently compares exact rational
  Hermite evaluation with a Sturm/odd-multiplicity criterion.

The Python check is regression evidence, not a premise of any Lean theorem.
The axiom audit must report only `propext`, `Classical.choice`, and `Quot.sound`.
The local MathFin source copy retains the pinned commit unmodified; only its
ignored build outputs are written. Shared AmericanConvexity sources are untouched.

Validated on 2026-09-06: full build passed (8697 jobs); all 49 audited results
use only the three standard axioms; 37 local Lean source files contain no
admitted proofs, custom axiom declarations, or `native_decide`. Exact checks
passed 120 Hermite/Sturm comparisons, five direct critical-count cases, and
eight SVI wing checks. The captured audit and machine-readable summary are
under `tmp/verification/`.

The requested brief paper is complete as a six-page draft in
`output/pdf/svi-certificate.pdf`, with editable source in
`paper/svi-certificate.tex`. Its mathematical derivation was reviewed against
the formal statements. Tectonic built without warnings; all six rendered
pages were visually inspected, all four references are present, and text
checks found no unresolved citations. The paper makes no novelty claim.
