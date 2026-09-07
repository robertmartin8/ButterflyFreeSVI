# Review of the proposed SVI certificate

Reviewed 2026-09-06 against [formal-mathfin issue 174](https://github.com/formal-applied-math/formal-mathfin/issues/174).

## Verdict

The argument is mathematically sound on the stated smooth, strictly positive
finite-strike variance domain. It supplies an explicit finite Boolean
polynomial-sign description, with separate actual-degree branches. It does not
supply a short conjunction of inequalities, nor establish novelty. The full determinant certificate and its finite Boolean polynomial-sign
expansion are now proved in Lean. The financial interpretation is also proved
for the forward-normalized Black–Scholes call, using MathFin's existing `bsV`
definition with strike-dependent SVI volatility.

## Checks

1. **Variance gate.** With sigma > 0, b >= 0 and |rho| <= 1, condition (A) is
   exact. For b > 0 and |rho| < 1 the minimum is attained and equals
   a + b sigma sqrt(1-rho^2). For |rho| = 1 the infimum is a, not attained;
   a = 0 is therefore admissible. For b = 0 the condition is a > 0.
2. **Substitution.** t = y + sqrt(1+y^2) is positive, with inverse
   y = (t-1/t)/2. No branch is lost. The stated A, B, D and K formulas and
   numerator are correct. The denominator is positive under the variance gate.
3. **Degree and wings.** The numerator has degree at most ten. Both displayed
   endpoint coefficients are correct. Lower degree must be selected before
   creating a companion matrix; a fixed generic degree-ten matrix would fail
   on saturated wings.
4. **Critical values.** The endpoint/minimum lemma is correct for every
   nonconstant real polynomial. The constant case must remain separate.
5. **Trace forms.** The Hermite--Tarski identity holds for the quotient by the
   original derivative, including non-squarefree derivatives. Multiplicities
   affect weights of the nondegenerate real evaluation direction, not its
   signature contribution. The four signs select exactly c > 0 and P(c) < 0.
6. **Denominators.** On each degree-d branch, ell = d p_d is nonzero. The
   maximum power is (2d+2)+2(d-2) = 4d-2 <= 38. Multiplication by ell^38 is
   positive and clears denominators. The companion entries and cleared matrix
   entries are polynomial expressions on that fixed degree branch.
7. **Signatures.** A real symmetric matrix has a real-rooted characteristic
   polynomial. Descartes is exact for that polynomial: the positive and
   negative root counts exhaust all nonzero roots, so the two Descartes upper
   bounds cannot have slack. Zero coefficients must be deleted when counting
   variations; zero eigenvalues cause no difficulty.
8. **Size.** Four 9 by 9 matrices yield 36 nonleading characteristic
   coefficients in the degree-ten branch. This counts sign-input polynomials,
   not their monomials or their total degrees in the five parameters.

## Precision changes to make in a write-up

- In formula (17), write the sum over r in supp(q), or explicitly
  0 <= r <= deg(q). An unrestricted sum makes the claim that every exponent
  is nonnegative literally false. The Lean definition uses finite support.
- Say “polynomial in the parameters on each fixed actual-degree branch.”
  The entire degree-dependent matrix construction is piecewise polynomial.
- Keep the result named a **Durrleman nonnegativity / strike-convexity
  certificate** unless the intended financial definition of butterfly-free
  separately includes the call-price tail condition. For asymptotically
  linear SVI wings, the strict right condition b(1+rho)<2 removes the
  nonzero call-price limit at the saturated right wing. The analogous strict
  left slope removes the zero-strike atom under the distributional pricing
  interpretation. These are separate from the g>=0 theorem.
- Distinguish 36 determinant-coefficient signs from a small or computationally
  inexpensive set of low-degree inequalities.

## References and scope of their use

- [Gaillard and Safey El Din, *Solving parameter-dependent semi-algebraic
  systems*, Theorem 2.4](https://arxiv.org/html/2402.07782v2#S2.SS2): the
  Hermite signature equals the Tarski query. This is the pointwise
  zero-dimensional theorem, not the paper's generic-only parameter
  classification algorithm. Its attribution is Basu--Pollack--Roy,
  Theorem 4.100. No generic specialization theorem is needed here because
  each univariate degree branch gives an explicit quotient basis.
- [Martini and Mingone, *No arbitrage SVI*](https://arxiv.org/abs/2005.03340):
  background on the full SVI domain. The gate and rational reduction above
  were checked directly; they are not inferred from an abstract.
- [Martini and Mingone, *Explicit no arbitrage domain for sub-SVIs via
  reparametrization*](https://arxiv.org/abs/2106.02418): its abstract explicitly
  describes the numerical minimization/root-finding in the earlier general
  characterization. This does not establish novelty of this certificate.

## Formal status

The combined `lake build` includes checked proofs of:

1. Actual first and second derivatives, rationalization, degree bound, both
   wing coefficients, and global Durrleman/polynomial sign equivalence.
2. Exact polynomial variance gate (A), including the nonattained zero-infimum
   cases; critical-value criterion and its all-degree assembly.
3. Four-query sign selection and finite distinct-critical-point counting.
4. Exact Descartes counting for real-rooted polynomials, including missing
   coefficients and zero roots; agreement of `signatureTest` with the inertia
   signature of the associated quadratic form.
5. Positive-scaling invariance, denominator-clearing identity and bounds for
   each of the four weights.
6. The explicit companion equals multiplication by X in the full quotient;
   its characteristic polynomial is f/lc(f), with no squarefreeness assumption.
7. `hermite_signature_eq_trace_signature`: all matrix/signature conversions
   identify the matrix signature with the weighted quotient trace-form signature.
8. `weightedTraceForm_realRoot_signature`: any multiplicity r>0 of a real
   root c contributes exactly sign(q(c)). The proof shows every element is
   its evaluation plus a nilpotent, its trace is r times evaluation, and the
   resulting quadratic form has rank at most one.
9. `weightedTraceForm_quadratic_signature`: every positive-quadratic power
   contributes zero. A finite correction procedure lifts a square root of -1
   through nilpotents; multiplication by it is an isometry to the negative
   form, so positive and negative inertia cancel.

The general assembly is now proved in `SVI/HermiteIdentity.lean`. It uses
signature additivity, an explicit root-preserving Chinese remainder algebra
equivalence, invariance under associated defining polynomials, and induction
over relatively prime prime powers. Monic real irreducibles are classified
into linear and positive completed-square quadratic factors. Real roots are
summed once; no squarefreeness assumption is introduced.

The final determinant predicate is proved in `SVI/MatrixCertificate.lean`.
`SVI/ParameterPolynomials.lean` constructs fixed-degree matrices over
`MvPolynomial (Fin 5) ℝ` and proves evaluation agrees with the real matrices.
`SVI/FiniteCertificate.lean` compiles the actual-degree selection and all four
characteristic sign-variation tests into a finite AND/OR formula of polynomial
sign atoms. `SVI/DomainFormula.lean` adds all admissibility conditions:

```
fullCertificateFormula.eval p = true ↔
  0 < p.sigma ∧ 0 ≤ p.b ∧ 0 ≤ 1-p.rho^2 ∧
  (∀ k, 0 < variance p k) ∧ (∀ k, 0 ≤ durrleman p k)
```

This is a literal finite formula construction, not an appeal to later
quantifier elimination. The construction keeps both characteristic coefficient
lists (Q and Q(-X)); the latter are redundant signed copies. It does not claim
to optimize the tree size or remove the known leading signs. The mathematical
36-nonleading-coefficient count in the generic degree-ten branch is unchanged.

The financial bridge is now proved in `SVI/BlackSmile.lean`,
`SVI/CallConvexity.lean`, and `SVI/BlackScholesBridge.lean`. The Gaussian
cancellation is proved, the first and second derivative factors are derived,
and convexity on positive strikes is equivalent to `g >= 0`. The normalized
call is identified with `MathFin.bsV K 0 (sqrt (w (log K))) 1 1`.
`fullCertificateFormula_iff_bsSmile_convex` packages the full-domain equivalence.

The separate tail conventions in the original discussion are explanatory
scope distinctions, not additional hypotheses of the theorem. This development
does not prove a tail-limit or atom-at-zero characterization, does not treat
sigma = 0, and does not claim a minimal inequality list or novelty. The formal
objective is the smooth positive-variance `g >= 0` domain and its convexity
interpretation; all of that is proved.

No missing theorem is supplied as an axiom. No `sorry` or `native_decide` is
used. `SVI/AxiomAudit.lean` audits the main results. The exact Python checker
remains implementation validation, not a replacement for the general theorem.
