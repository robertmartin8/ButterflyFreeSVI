#!/usr/bin/env python3
"""Exact rational implementation and independent Sturm regression checks.
No numeric eigenvalues, minimization, or root approximations. This is validation,
not a replacement for the proved Lean Hermite--Tarski theorem.
"""
from fractions import Fraction as F
import random


def poly(p):
    p = list(map(F, p))
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p or [F(0)]


def add(p, q):
    return poly([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def scale(p, c):
    return poly([c*x for x in p])


def mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return poly(r)


def deriv(p):
    return poly([i*p[i] for i in range(1, len(p))])


def divmod_poly(p, q):
    p, q = poly(p), poly(q)
    assert q != [0]
    out = [F(0)] * max(1, len(p)-len(q)+1)
    while p != [0] and len(p) >= len(q):
        j, c = len(p)-len(q), p[-1]/q[-1]
        out[j] = c
        p = add(p, [F(0)]*j + scale(q, -c))
    return poly(out), p


def exactdiv(p, q):
    r, rem = divmod_poly(p, q)
    assert rem == [0]
    return r


def monic(p):
    return scale(p, 1/p[-1]) if p != [0] else p


def gcd(p, q):
    while q != [0]:
        p, q = q, divmod_poly(p, q)[1]
    return monic(p)


def variations(xs):
    signs = [1 if x > 0 else -1 for x in xs if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def mm(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def char_coeffs(a):
    """Faddeev--LeVerrier, descending characteristic coefficients."""
    n, b, out = len(a), identity(len(a)), [F(1)]
    for k in range(1, n+1):
        b = mm(a, b)
        c = -trace(b)/k
        out.append(c)
        for i in range(n):
            b[i][i] += c
    return out


def signature(a):
    cs = char_coeffs(a)
    return variations(cs) - variations([c*(-1)**i for i, c in enumerate(cs)])


def negative_critical_count(p):
    p, f = poly(p), deriv(p)
    n = len(f)-1
    assert n >= 1
    c = [[F(0)]*n for _ in range(n)]
    for i in range(1, n):
        c[i][i-1] = F(1)
    for i in range(n):
        c[i][-1] = -f[i]/f[-1]
    weights = [mul([0, 0, 1], mul(p, p)), mul([0, 1], mul(p, p)),
               mul([0, 0, 1], p), mul([0, 1], p)]
    maxpower = max(map(len, weights))-1 + 2*(n-1)
    power, traces = identity(n), []
    for _ in range(maxpower+1):
        traces.append(trace(power))
        power = mm(power, c)
    sigs = []
    for q in weights:
        h = [[sum(q[r]*traces[i+j+r] for r in range(len(q)))
              for j in range(n)] for i in range(n)]
        assert h == list(map(list, zip(*h)))
        sigs.append(signature(h))
    count4 = sigs[0] + sigs[1] - sigs[2] - sigs[3]
    assert count4 >= 0 and count4 % 4 == 0
    return count4 // 4


def certificate(p):
    p = poly(p)
    if len(p) == 1:
        return p[0] >= 0
    if p[-1] <= 0 or p[0] < 0:
        return False
    return len(p) == 2 or negative_critical_count(p) == 0


def positive_root_count(p):
    """Sturm count on (0,+infinity); strip the excluded root at zero."""
    p = poly(p)
    while p[0] == 0:
        p = p[1:]
    seq = [p, deriv(p)]
    if seq[-1] == [0]:
        return 0
    while True:
        rem = scale(divmod_poly(seq[-2], seq[-1])[1], -1)
        if rem == [0]:
            break
        seq.append(rem)
    return variations([q[0] for q in seq]) - variations([q[-1] for q in seq])


def sturm_nonnegative(p):
    """Independent criterion: positive initial sign and no odd-multiplicity
    positive roots. Yun's squarefree decomposition identifies multiplicities."""
    p = poly(p)
    if p == [0]:
        return True
    if next(x for x in p if x) < 0:
        return False
    c = gcd(p, deriv(p))
    w, multiplicity = exactdiv(monic(p), c), 1
    while len(w) > 1:
        y = gcd(w, c)
        factor = exactdiv(w, y)
        if multiplicity % 2 and positive_root_count(factor):
            return False
        w, c = y, exactdiv(c, y)
        multiplicity += 1
    return True


def svi(a, b, rho, m, sigma):
    a, b, rho, m, sigma = map(F, (a, b, rho, m, sigma))
    d = poly([1, 0, 1])
    aa = poly([b*sigma*(1-rho), 2*a, b*sigma*(1+rho)])
    bb = poly([-b*(1-rho), 0, b*(1+rho)])
    kk = poly([-sigma, 2*m, sigma])
    z = add(scale(mul(aa, d), 2), scale(mul(kk, bb), -1))
    p = add(scale(mul(d, mul(z, z)), 4*sigma),
            scale(mul(mul(mul(aa, mul(bb, bb)), d), add(aa, [0, 8])), -sigma))
    return add(p, scale(mul([0, 0, 0, 1], mul(aa, aa)), 64*b))


def main():
    cases = [[0], [1], [-1], [0, 1], [0, -1], [1, -2, 1],
             [0, -1, 1], [1, 0, -2, 0, 1], [-1, 3, -3, 1]]
    # Positive tangency, negative repeated stationary point, and zero endpoint.
    cases += [mul([-1, 1], [-1, 1]), add(mul(mul([-1, 1], [-1, 1]),
                  mul([-1, 1], [-1, 1])), [-1]), [0, 0, 1]]
    rng = random.Random(174)
    for _ in range(100):
        cases.append(poly([rng.randint(-4, 4) for _ in range(rng.randint(2, 8))]))
    params = [(1, 0, 0, 0, 1), (1, F(1, 2), 0, 0, 1),
              (F(-1, 4), F(1, 2), 0, 0, 1), (1, 2, 0, 0, 1),
              (0, 1, 1, 0, 1), (0, 1, -1, 0, 1),
              (F(1, 10), 3, 0, 0, 1), (1, 1, F(1, 2), -2, 1)]
    for a, b, r, m, s in params:
        p = svi(a, b, r, m, s)
        assert len(p) <= 11
        assert p[0] == b*b*s**3*(1-r)**2*(4-b*b*(1-r)**2)
        assert (p[10] if len(p) > 10 else 0) == b*b*s**3*(1+r)**2*(4-b*b*(1+r)**2)
        cases.append(p)
    for i, p in enumerate(cases):
        assert certificate(p) == sturm_nonnegative(p), (i, p)
    # Exercise the four matrices even when endpoint checks would short-circuit.
    for p, count in [([1, -2, 1], 0), ([-1, 0, 1], 0),
                     ([0, -1, 1], 1), ([-1, 4, -6, 4, -1], 0),
                     ([0, -4, 6, -4, 1], 1)]:
        assert negative_critical_count(poly(p)) == count
    print(f'PASS: {len(cases)} exact Hermite/Sturm comparisons; 5 direct critical-count cases; 8 SVI wing checks')


if __name__ == '__main__':
    main()
