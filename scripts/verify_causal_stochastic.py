#!/usr/bin/env python3
"""Floating-point checks for causal averages with one-sided weights and for Schatten averages.

Usage: python3 verify_causal_stochastic.py output.json
The checks are illustrations and are not part of any proof.
"""
import itertools
import json
import sys

import numpy as np

rng = np.random.default_rng(20261221)
checks = []
data = {}


def check(name, ok, **info):
    checks.append({"name": name, "pass": bool(ok), **info})
    print("PASS" if ok else "FAIL", name, info, flush=True)


def lr_norm(A, r, iters=400, tol=1e-10):
    """Norm of a nonnegative matrix on l^r by Boyd's power method (a lower bound at every step)."""
    x = np.ones(A.shape[1])
    old = 0.0
    for _ in range(iters):
        x = x / np.sum(x**r) ** (1 / r)
        y = A @ x
        new = np.sum(y**r) ** (1 / r)
        if new == 0:
            return 0.0
        if abs(new - old) < tol * new:
            break
        old = new
        x = (A.T @ y ** (r - 1)) ** (1 / (r - 1))
    return float(new)


def avg_matrix(n, m):
    """Average over the m preceding cells."""
    i, j = np.indices((n, n))
    return ((i - j >= 1) & (i - j <= m)) / m


def weighted(A, logw, r):
    """The operator A on l^r(w), as a matrix on l^r."""
    return A * np.exp((logw[:, None] - logw[None, :]) / r)


def gauss(f, a, b, k=60):
    x, c = np.polynomial.legendre.leggauss(k)
    return 0.5 * (b - a) * np.sum(c * f(0.5 * (b - a) * x + 0.5 * (a + b)))


def two_sided(r, x):
    return (1 - np.exp(-x)) / x * (np.expm1(x / (r - 1)) / (x / (r - 1))) ** (r - 1)


# 1. orientation of the class and growth of the two-sided product
worst_fwd, worst_bwd = 0.0, np.inf
for r in (1.25, 1.5, 2.0, 3.0):
    for a in (0.1, 1.0, 4.0):
        for h in (0.01, 0.1, 1.0, 5.0):
            c = 7.0
            w = lambda t: np.exp(-a * (t - c))
            s = lambda t: w(t) ** (-1 / (r - 1))
            fut_w, past_s = gauss(w, c, c + h) / h, gauss(s, c - h, c) / h
            past_w, fut_s = gauss(w, c - h, c) / h, gauss(s, c, c + h) / h
            worst_fwd = max(worst_fwd, fut_w * past_s ** (r - 1))
            worst_bwd = min(worst_bwd, past_w * fut_s ** (r - 1))
check("output-future/input-past constant of exp(-at) is at most 1", worst_fwd <= 1 + 1e-12, value=worst_fwd)
check("the opposite orientation has products at least 1", worst_bwd >= 1 - 1e-12, value=float(worst_bwd))

rows = []
for r in (1.5, 2.0, 3.0):
    for T in (10.0, 50.0, 100.0):
        a = 0.5
        parts = np.linspace(0, T, 201)
        iw = sum(gauss(lambda t: np.exp(-a * t), u, v, 20) for u, v in zip(parts, parts[1:]))
        isg = sum(gauss(lambda t: np.exp(a * t / (r - 1)), u, v, 20) for u, v in zip(parts, parts[1:]))
        quad = iw / T * (isg / T) ** (r - 1)
        cf = two_sided(r, a * T)
        lower = 0.5 * ((r - 1) / 2) ** (r - 1) * np.exp(a * T) / (a * T) ** r
        rows.append({"r": r, "alpha": a, "T": T, "quadrature": quad, "closed_form": cf, "lower_bound": lower})
data["two_sided_product"] = rows
check("closed form of the two-sided product", all(abs(q["quadrature"] / q["closed_form"] - 1) < 1e-9 for q in rows))
check("lower bound for the two-sided product",
      all(q["lower_bound"] <= q["closed_form"] for q in rows if 0.5 * q["T"] >= max(1, q["r"] - 1)))

# 2. causal averages on L^r(exp(-at)) on (0,T): uniform in T and h
rows = []
n = 600
for r in (1.5, 3.0):
    for T in (10.0, 50.0, 100.0):
        dx = T / n
        t = (np.arange(n) + 0.5) * dx
        best = max(lr_norm(weighted(avg_matrix(n, m), -0.5 * t, r), r) for m in (1, 4, 16, 64, 256))
        rows.append({"r": r, "T": T, "sup_norm": best, "two_sided_product": two_sided(r, 0.5 * T)})
data["averages_exponential_weight"] = rows
check("averages on L^r(exp(-t/2)dt) have norm at most 1 for T=10,50,100", all(q["sup_norm"] <= 1 + 1e-9 for q in rows),
      largest=max(q["sup_norm"] for q in rows))
T = 50.0
t = (np.arange(n) + 0.5) * T / n
# on the whole line the norm on L^r(exp(at)dt) is the integral of the conjugated kernel,
# (exp(ah/r) - 1) / (ah/r), which grows exponentially with the window h
rows = []
for m in (16, 64, 128, 256):
    dx = T / n
    line = float(np.mean(np.exp(0.25 * dx * np.arange(1, m + 1))))
    rows.append({"h": m * dx, "norm": lr_norm(weighted(avg_matrix(n, m), 0.5 * t, 2.0), 2.0), "whole_line": line,
                 "formula": float(np.expm1(0.25 * m * dx) / (0.25 * m * dx))})
data["averages_increasing_exponential"] = rows
check("for exp(+t/2) the norms of the averages grow like (exp(h/4)-1)/(h/4)",
      all(0.9 * q["whole_line"] <= q["norm"] <= q["whole_line"] * (1 + 1e-9) for q in rows),
      norms=[q["norm"] for q in rows], formula=[q["formula"] for q in rows])

# 3. the constants 1/2 and 2 for two-weight pairs
lo, hi = np.inf, 0.0
n = 192
mats = {m: avg_matrix(n, m) for m in (1, 2, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192)}
for trial in range(24):
    r = (1.5, 2.0, 3.0)[trial % 3]
    cells = 24
    lw = np.repeat(rng.normal(0, 1.5, cells) - rng.uniform(0, 0.5) * np.arange(cells), n // cells)
    ls = np.repeat(rng.normal(0, 1.5, cells) + rng.uniform(0, 0.5) * np.arange(cells), n // cells)
    w, sg = np.exp(lw), np.exp(ls)
    W, S = np.r_[0, np.cumsum(w)], np.r_[0, np.cumsum(sg)]
    K = 0.0
    for l in range(1, n // 2 + 1):
        c = np.arange(l, n - l + 1)
        K = max(K, np.max((W[c + l] - W[c]) / l * ((S[c] - S[c - l]) / l) ** (r - 1)))
    # f -> A(f sigma) from L^r(sigma) to L^r(w)
    best = max(lr_norm(w[:, None] ** (1 / r) * A * sg[None, :] ** (1 - 1 / r), r) for A in mats.values())
    q = best / K ** (1 / r)
    lo, hi = min(lo, q), max(hi, q)
data["two_weight_ratio"] = {"min": lo, "max": hi}
check("1/2 <= sup_h norm / K^(1/r) <= 2 for random pairs", lo >= 0.5 - 1e-9 and hi <= 2, min=lo, max=hi)

# 4. exponential modes
u = np.linspace(0.01, 3, 40)
err = 0.0
for lam in (0.3, 1.0, 5.0):
    h, c = np.polynomial.laguerre.laggauss(60)
    for v in u:
        # int_v^infty 4 lam^2 exp(-2 lam h) dh = 2 lam exp(-2 lam v)
        val = np.sum(c * 4 * lam**2 * np.exp(-2 * lam * v)) / (2 * lam)
        err = max(err, abs(val - 2 * lam * np.exp(-2 * lam * v)))
    err = max(err, abs(np.sum(c * h) - 1))
check("exponential kernel as a mixture of averages with total mass one", err < 1e-10, error=err)
n, T = 600, 50.0
dx = T / n
t = (np.arange(n) + 0.5) * dx
i, j = np.indices((n, n))
rows = []
for r in (1.5, 3.0):
    for lam in (0.01, 0.1, 1.0, 5.0):
        ker = np.where(i > j, np.exp(-2 * lam * np.maximum(i - j - 1, 0) * dx) * -np.expm1(-2 * lam * dx), 0.0)
        rows.append({"r": r, "lambda": lam, "norm": lr_norm(weighted(ker, -0.5 * t, r), r)})
data["exponential_modes"] = rows
check("exponential modes on L^r(exp(-t/2)dt) have norm at most 1", all(q["norm"] <= 1 + 1e-9 for q in rows),
      largest=max(q["norm"] for q in rows))

# 5. transfer to nonincreasing weights
worst, inc_worst = 0.0, 0.0
for trial in range(60):
    n = 40
    A = np.tril(rng.normal(size=(n, n)))
    base = np.linalg.norm(A, 2)
    steps = rng.exponential(0.6, n) * (rng.random(n) < 0.5)
    w = np.exp(-np.cumsum(steps))
    worst = max(worst, np.linalg.norm(np.sqrt(w)[:, None] * A / np.sqrt(w)[None, :], 2) / base)
    inc_worst = max(inc_worst, np.linalg.norm(A / np.sqrt(w)[:, None] * np.sqrt(w)[None, :], 2) / base)
check("causal matrices keep their norm under nonincreasing weights", worst <= 1 + 1e-10, ratio=float(worst))
check("the norm may grow under increasing weights", inc_worst > 10, ratio=float(inc_worst))
worst = 0.0
for trial in range(30):
    n, r = 60, (1.5, 3.0, 4.0)[trial % 3]
    A = np.tril(rng.exponential(size=(n, n)) * (rng.random((n, n)) < 0.3))
    lw = -np.cumsum(rng.exponential(0.4, n) * (rng.random(n) < 0.4))
    worst = max(worst, lr_norm(weighted(A, lw, r), r) / lr_norm(A, r))
check("the same for nonnegative causal matrices on l^r", worst <= 1 + 1e-6, ratio=worst)

# 6. commutators with Hoelder functions
n = 400
dx = 0.05
t = (np.arange(n) + 0.5) * dx
worst = 0.0
for beta in (0.25, 0.5, 1.0):
    b = np.abs(t - 7.3) ** beta
    for m in (8, 32, 128):
        for r in (1.5, 3.0):
            A = avg_matrix(n, m) * np.abs(b[:, None] - b[None, :]) ** 2
            bound = 2 * (2 * m * dx) ** (2 * beta)
            worst = max(worst, lr_norm(weighted(A, -0.5 * t, r), r) / bound)
check("commutator bound 2 K^(1/r) (L (2h)^beta)^2", worst <= 1, ratio=worst)


# 7. Schatten classes
def schatten(M, q):
    return np.sum(np.linalg.svd(M, compute_uv=False) ** q) ** (1 / q)


def window_integrals(values, h, t):
    """Integral over [t-h, t) of the function with the given values on the cells [k, k+1); shape (len(t), n)."""
    K = len(values)
    prim = np.vstack([np.zeros(values.shape[1]), np.cumsum(values, axis=0)])

    def at(x):
        x = np.clip(x, 0, K)
        k = np.minimum(x.astype(int), K - 1)
        return prim[k] + (x - k)[:, None] * values[k]

    return at(t) - at(t - h)


def nodes(K, windows, k=24):
    """Gauss nodes and weights between the points where the window integrals change their form."""
    cells = np.arange(K + 1.0)
    pts = np.unique(np.concatenate([cells] + [h + cells for h in windows]))
    x, c = np.polynomial.legendre.leggauss(k)
    a, b = pts[:-1, None], pts[1:, None]
    return (0.5 * (b - a) * x + 0.5 * (a + b)).ravel(), (0.5 * (b - a) * c).ravel()


def single_ratio(f, h, p, q):
    """Norm of the square function of one average divided by the norm of f in L^p(l^q); f has shape (cells, N)."""
    t, c = nodes(len(f), [h])
    out = np.sum((np.maximum(window_integrals(np.abs(f) ** 2, h, t), 0) / h) ** (q / 2), axis=1) ** (p / q)
    return (np.sum(c * out) / np.sum(np.sum(np.abs(f) ** q, axis=1) ** (p / q))) ** (1 / p)


def random_ratio(f, hs, q):
    """The same for signed sums of averages in L^2, over all signs; f has shape (number of windows, cells, N)."""
    M, K, _ = f.shape
    t, c = nodes(K, hs)
    # the windows [t-h, t) and [t-h', t) intersect in the shorter one
    pair = np.array([[window_integrals(f[a] * f[b], min(hs[a], hs[b]), t) / np.sqrt(hs[a] * hs[b])
                      for b in range(M)] for a in range(M)])
    top = bottom = 0.0
    for signs in itertools.product((1.0, -1.0), repeat=M):
        e = np.array(signs)
        entries = np.maximum(np.einsum("a,b,abtn->tn", e, e, pair), 0)
        top += np.sum(c * np.sum(entries ** (q / 2), axis=1) ** (2 / q))
        bottom += np.sum(np.sum(np.abs(np.einsum("a,akn->kn", e, f)) ** q, axis=1) ** (2 / q))
    return np.sqrt(top / bottom)


def single_search(N, q, trials=60):
    """Largest ratio at p = 2 over the example of the paper, its perturbations and random functions."""
    best = single_ratio(np.eye(N), 400.0 * N, 2, q)
    for trial in range(trials):
        f = np.eye(N) + 0.2 * rng.normal(size=(N, N)) if trial % 2 else rng.normal(size=(rng.integers(1, 9), N))
        best = max(best, single_ratio(f, float(np.exp(rng.uniform(-1, 7))) * N, 2, q))
    return float(best)


def random_search(N, q, trials=60):
    """Largest ratio for N windows over the example of the paper, its perturbations and random functions."""
    f0 = np.zeros((N, 1, N))
    f0[np.arange(N), 0, np.arange(N)] = 1
    hs0 = 100.0 ** np.arange(1, N + 1)
    best = random_ratio(f0, hs0, q)
    for trial in range(trials):
        if trial % 2:
            f, hs = f0 + 0.2 * rng.normal(size=f0.shape), hs0 * np.exp(rng.normal(size=N))
        else:
            f, hs = rng.normal(size=(N, rng.integers(1, 4), N)), np.exp(rng.uniform(-1, 6, N))
        best = max(best, random_ratio(f, hs, q))
    return float(best)


def is_least_constant(value, best):
    """No ratio exceeds the value, and some ratio comes within one per cent of it."""
    return 0.99 * value <= best <= (1 + 1e-6) * value


rows = [{"range": "p=2, q<2, one average", "N": N, "q": q, "constant": N ** (1 / q - 0.5),
         "largest_ratio": single_search(N, q)} for N in (2, 4, 8) for q in (1.0, 1.5)]
rows += [{"range": "p=2, q>2, N averages with signs", "N": N, "q": q, "constant": N ** (0.5 - 1 / q),
          "largest_ratio": random_search(N, q)} for N in (2, 3, 4) for q in (3.0, 8.0)]
data["least_constants"] = rows
check("the least constants at p=2 are N^|1/2-1/q|", all(is_least_constant(q["constant"], q["largest_ratio"]) for q in rows),
      min_quotient=min(q["largest_ratio"] / q["constant"] for q in rows),
      max_quotient=max(q["largest_ratio"] / q["constant"] for q in rows))
factors = (2**-0.5, 0.98, 1.02, 2**0.5)
check("the same test rejects the constants multiplied by 2^(-1/2), 0.98, 1.02 and 2^(1/2), in every case",
      not any(is_least_constant(a * q["constant"], q["largest_ratio"]) for q in rows for a in factors))
rows = []
for p in (2.0, 3.0, 6.0):
    for N in (2, 8):
        for q in (1.0, 1.5):
            for M in (2.0, 5.0):
                rows.append({"p": p, "N": N, "q": q, "M": M, "ratio": float(single_ratio(np.eye(N), M * N, p, q)),
                             "lower_bound": (M - 1) ** (1 / p) * M**-0.5 * N ** (1 / q - 0.5),
                             "upper_bound": N ** (1 / q - 0.5)})
data["window_lower_bound"] = rows
check("the example with window M N lies between (M-1)^(1/p) M^(-1/2) N^(1/q-1/2) and N^(1/q-1/2)",
      all(q["lower_bound"] <= q["ratio"] <= q["upper_bound"] * (1 + 1e-6) for q in rows))
n, m, N = 200, 17, 5
f = np.zeros((n + m, N, N))
f[:n] = rng.normal(size=(n, N, N))
e = np.array([schatten(M, 2) ** 2 for M in f])
out = avg_matrix(n + m, m) @ e
check("Hilbert-Schmidt isometry", abs(out.sum() / e.sum() - 1) < 1e-12, error=float(abs(out.sum() / e.sum() - 1)))

res = {"status": "ALL PASS" if all(c["pass"] for c in checks) else "FAILURES",
       "numpy": np.__version__, "checks": checks, "data": data}
with open(sys.argv[1], "w") as fh:
    json.dump(res, fh, indent=1, default=float)
    fh.write("\n")
print(res["status"])
