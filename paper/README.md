# SVI certificate manuscript

**An algebraic criterion for butterfly-free SVI smiles**  
Robert Martin, Dianoa Labs. September 2026 draft.

- [PDF](../output/pdf/svi-certificate.pdf)
- [Editable LaTeX](svi-certificate.tex)

The eight-page paper introduces SVI and its butterfly-arbitrage constraint, summarizes the work of Gatheral, Gatheral–Jacquier, and Martini–Mingone, and gives an exact algebraic membership criterion for nonnegative scale and strictly positive variance. It presents the degree-ten determinant criterion, a separate quadratic criterion for zero scale, an exact numerical example, and a dedicated formal-verification section. The author footnote follows the American put paper. The ButterflyFreeSVI repository is cited explicitly.

Build from the repository root:

```sh
tectonic --outdir output/pdf paper/svi-certificate.tex
```

The layout follows the AmericanConvexity sister paper: 11-point Latin Modern, standard article class, one-inch margins. References are embedded in the LaTeX source.

Reproduce the numerical example with `python3 scripts/paper_example.py` from the repository root. Exact characteristic-coefficient signs and signatures are saved in `paper/numerics/certificate_example.json`; an independent Sturm test checks both decisions.

Reproduce the smile/CDF figure with `python3 scripts/plot_paper_example.py`
(requires NumPy, SciPy, and Matplotlib). The vector figure is
`paper/figures/smiles-cdfs.pdf`. The CDF uses the analytic call derivative,
including the smile correction, with a close-up of the rejected curve's
upper-tail violation. Finite-difference checks of both the call derivative
and CDF derivative are recorded in `paper/numerics/plot_checks.json`.

PDF quality check: rendered and visually inspected all eight pages; final Tectonic build has no warnings or unresolved references. The full mathematical proof is in the manuscript; formal-verification claims refer to the accompanying checked source.
