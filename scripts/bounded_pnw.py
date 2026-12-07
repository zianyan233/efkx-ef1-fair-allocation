"""Fixed-parameter exact penalized Nash welfare and EF1 + EFkX completion.

allocate(rows, k) accepts a rectangular matrix of nonnegative rational values
(integers, Fraction, or rational strings). Bundles contain zero-based good IDs.
"""

from fractions import Fraction as F
from itertools import combinations


def gamma_sign(k, r):
    """Sign of r-gamma_k for rational r >= 0."""
    assert r >= 0
    return k*r*r-r-k


def score_cmp(k, first, other):
    """Compare P / gamma^a and Q / gamma^b exactly in Q(gamma_k)."""
    p, a = first
    q, b = other
    if a > b:
        return -score_cmp(k, other, first)
    const, linear = F(p), F(0)
    for _ in range(b-a):
        const, linear = linear, const+linear/k
    if not linear:
        return (const > q) - (const < q)
    cut = (q-const)/linear
    if cut < 0:
        return 1
    sign = gamma_sign(k, cut)
    return (sign < 0) - (sign > 0)


def global_partial(rows, k):
    """Exact optimum on a positive-matching instance, using each owner's top 2kn goods."""
    n = len(rows)
    candidates = []
    for row in rows:
        ranked = sorted((g for g, v in enumerate(row) if v > 0), key=row.__getitem__,
                        reverse=True)[:2*k*n]
        bundles = []
        for size in range(1, min(2*k, len(ranked))+1):
            for bundle in combinations(ranked, size):
                bundles.append((bundle, sum((row[g] for g in bundle), F(0))))
        candidates.append(bundles)

    best_score, best_bundles = (F(0), 0), None
    path, used = [], set()

    def visit(i, numerator, exponent):
        nonlocal best_score, best_bundles
        if i == n:
            trial = (numerator, exponent)
            if score_cmp(k, trial, best_score) > 0:
                best_score, best_bundles = trial, [list(b) for b in path]
            return
        for b, value in candidates[i]:
            if used.isdisjoint(b):
                used.update(b)
                path.append(b)
                visit(i+1, numerator*value, exponent+len(b)-1)
                path.pop()
                used.difference_update(b)

    visit(0, F(1), 0)
    if best_bundles is None:
        raise ValueError("global_partial requires a positive matching")
    return best_bundles


def find_cycle(edges):
    seen, path, on_path = set(), [], set()

    def visit(i):
        seen.add(i)
        path.append(i)
        on_path.add(i)
        for j in edges[i]:
            if j in on_path:
                return path[path.index(j):]
            if j not in seen:
                cycle = visit(j)
                if cycle:
                    return cycle
        path.pop()
        on_path.remove(i)
        return []

    for i in range(len(edges)):
        if i not in seen:
            cycle = visit(i)
            if cycle:
                return cycle
    return []


def complete(rows, bundles):
    pool = set(range(len(rows[0]))).difference(*bundles)
    for g in sorted(pool):
        while True:
            totals = [[sum(row[h] for h in b) for b in bundles] for row in rows]
            edges = [[j for j, v in enumerate(row) if v > row[i]]
                     for i, row in enumerate(totals)]
            cycle = find_cycle(edges)
            if not cycle:
                incoming = {j for outgoing in edges for j in outgoing}
                source = next(i for i in range(len(rows)) if i not in incoming)
                bundles[source].append(g)
                break
            assigned = [bundles[i] for i in cycle]
            for pos, i in enumerate(cycle):
                bundles[i] = assigned[(pos+1) % len(cycle)]
    return bundles


def allocate(rows, k):
    """Complete fair allocation, including instances with deficient positive support."""
    rows = [list(map(F, row)) for row in rows]
    if not rows or not isinstance(k, int) or k < 1:
        raise ValueError("need at least one agent and a positive integer k")
    n, m = len(rows), len(rows[0])
    if any(len(row) != m or any(v < 0 for v in row) for row in rows):
        raise ValueError("expected rectangular nonnegative rows")
    match = {}

    def augment(i, seen):
        for g, v in enumerate(rows[i]):
            if v > 0 and g not in seen:
                seen.add(g)
                if g not in match or augment(match[g], seen):
                    match[g] = i
                    return True
        return False

    for i in range(n):
        augment(i, set())
    unmatched = set(range(n)).difference(match.values())
    reached, removed = set(unmatched), set()
    stack = list(unmatched)
    while stack:
        i = stack.pop()
        for g, v in enumerate(rows[i]):
            if v > 0 and g not in removed:
                removed.add(g)
                j = match[g]
                if j not in reached:
                    reached.add(j)
                    stack.append(j)
    bundles = [[] for _ in rows]
    for g in removed:
        bundles[match[g]].append(g)
    agents = sorted(set(range(n))-reached)
    goods = sorted(set(range(m))-removed)
    if agents:
        reduced = [[rows[i][g] for g in goods] for i in agents]
        part = complete(reduced, global_partial(reduced, k))
        for i, b in zip(agents, part):
            bundles[i] = [goods[g] for g in b]
    else:
        bundles[min(unmatched)] = goods
    return bundles
