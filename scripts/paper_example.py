#!/usr/bin/env python3
"""Reproduce the manuscript example using rational determinant coefficients."""
import json
from pathlib import Path

import check_certificate as c


def evaluate(m):
    p = c.svi(c.F(1, 10), c.F(1, 2), 0, m, c.F(1, 5))
    f = c.deriv(p)
    n = len(f) - 1
    companion = [[c.F(0)] * n for _ in range(n)]
    for i in range(1, n):
        companion[i][i - 1] = c.F(1)
    for i in range(n):
        companion[i][-1] = -f[i] / f[-1]
    weights = [c.mul([0, 0, 1], c.mul(p, p)),
               c.mul([0, 1], c.mul(p, p)),
               c.mul([0, 0, 1], p), c.mul([0, 1], p)]
    power, traces = c.identity(n), []
    for _ in range(39):
        traces.append(c.trace(power))
        power = c.mm(power, companion)
    matrices = []
    for q in weights:
        # Positive scalar clearing preserves the characteristic coefficient signs.
        h = [[sum(q[r] * traces[i+j+r] for r in range(len(q)))
              for j in range(n)] for i in range(n)]
        coeffs = c.char_coeffs(h)
        vp = c.variations(coeffs)
        vn = c.variations([v * (-1)**i for i, v in enumerate(coeffs)])
        matrices.append(dict(coefficient_signs=[(v > 0) - (v < 0) for v in coeffs],
                             positive_variations=vp, negative_variations=vn,
                             signature=vp-vn))
    s = [h['signature'] for h in matrices]
    count = (s[0] + s[1] - s[2] - s[3]) // 4
    accepted = p[0] >= 0 and p[-1] > 0 and count == 0
    assert count == c.negative_critical_count(p)
    assert accepted == c.sturm_nonnegative(p)
    return dict(m=str(m), p0=str(p[0]), p10=str(p[-1]), matrices=matrices,
                negative_critical_count=count, butterfly_free=accepted)


if __name__ == '__main__':
    rows = [evaluate(c.F(1, 2)), evaluate(c.F(1))]
    assert [r['butterfly_free'] for r in rows] == [True, False]
    assert [[h['signature'] for h in r['matrices']] for r in rows] == [
        [2, -2, 2, -2], [4, 0, 2, -2]]
    t = c.F(4)
    p = c.svi(c.F(1, 10), c.F(1, 2), 0, 1, c.F(1, 5))
    value = sum(v*t**i for i, v in enumerate(p))
    g = value / (16*c.F(1, 5)*((t+1)**2/10)**2*(1+t*t)**3)
    assert g == -c.F(11553, 314432)
    output = Path(__file__).resolve().parents[1] / 'paper/numerics/certificate_example.json'
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(dict(cases=rows, rejection_witness=str(g)), indent=2)+'\n')
    print(json.dumps(rows, indent=2))
