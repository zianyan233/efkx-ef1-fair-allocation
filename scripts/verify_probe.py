"""Exact certificates for the EFkX probe. Run with OPENBLAS_NUM_THREADS=1."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import floor, isqrt, prod

from bounded_pnw import allocate, gamma_sign, global_partial, score_cmp


def utility(row, bundle):
    return sum((row[g] for g in bundle), F(0))


def fairness(rows, bundles, k):
    """Test actual deletions, including zero-valued goods. Cap both factors at one."""
    ef1 = efkx = F(1)
    for i, row in enumerate(rows):
        own = utility(row, bundles[i])
        for bundle in bundles:
            total = utility(row, bundle)
            best_removal = min((total - row[g] for g in bundle), default=0)
            worst_removal = max(total - utility(row, d)
                                for d in combinations(bundle, min(k, len(bundle))))
            if best_removal:
                ef1 = min(ef1, own / best_removal)
            if worst_removal:
                efkx = min(efkx, own / worst_removal)
    return ef1, efkx


def gamma_floor(k, scale):
    return (scale + isqrt((4*k*k+1)*scale*scale)) // (2*k)


def lambda_floor(k, scale):
    return ((2-k)*scale + isqrt((k*k+4)*scale*scale)) // 2


def exceeds_threshold(value, base, k, threshold):
    """Strict comparison against theta* or lambda*, even at zero base."""
    if not base:
        return value > 0
    r = value/base
    if threshold == 'theta':
        return r*r-k*r-1 > 0
    return r > 1 and (r-1)*(r-1+k) > 1


def envy_edges(rows, bundles):
    return {(i, j) for i, row in enumerate(rows) for j, b in enumerate(bundles)
            if utility(row, b) > utility(row, bundles[i])}


def ece_insert(rows, bundles, recipient, good):
    """A trace instruction is legal only if there is no cycle and recipient is a source."""
    assert all(good not in bundle for bundle in bundles)
    edges = envy_edges(rows, bundles)
    agents = range(len(rows))
    assert not any(j == recipient for _, j in edges)
    assert any(all(order.index(i) < order.index(j) for i, j in edges)
               for order in permutations(agents))
    bundles[recipient].append(good)


def drafting(rows, k, initial_queue, completion, thresholds=None):
    """Replay Algorithm 4 with smallest-index favorite and an explicit ECE trace."""
    n, m = len(rows), len(rows[0])
    assert m > n and k <= m
    classes, times, held = [0]*n, [0]*n, [None]*n
    pool = set(range(m))
    clock = 0
    for i in initial_queue:
        assert held[i] is None
        clock += 1
        times[i] = clock
        row = rows[i]
        g = max(sorted(pool), key=row.__getitem__)
        for cls, name, eligible in [(1, 'theta', (2, 3)), (2, 'lambda', (3,))]:
            def passes(j):
                v = row[held[j]]
                if thresholds is None:
                    return exceeds_threshold(v, row[g], k, name)
                return v > thresholds[cls-1]*row[g]
            holders = [j for j in range(n) if classes[j] in eligible and passes(j)]
            if holders:
                j = max(holders, key=lambda j: row[held[j]])
                held[i], held[j] = held[j], None
                classes[i], classes[j] = cls, 0
                break
        else:
            held[i], classes[i] = g, 3
            pool.remove(g)
    assert all(h is not None for h in held)
    bundles = [[g] for g in held]
    order = sorted(range(n), key=lambda i: (classes[i], times[i]), reverse=True)
    for rnd in range(1, k+1):
        for i in order:
            if pool and (classes[i] == 3 or (classes[i] == 2 and rnd < k)):
                g = max(sorted(pool), key=rows[i].__getitem__)
                pool.remove(g)
                bundles[i].append(g)
    for j, g in completion:
        assert g in pool
        ece_insert(rows, bundles, j, g)
        pool.remove(g)
    assert not pool
    return bundles, classes


def check_identical_draft(n, k, scale):
    r = F(lambda_floor(k, scale), scale)
    assert r > 1 and not exceeds_threshold(r, F(1), k, 'lambda')
    assert exceeds_threshold(r+F(1, scale), F(1), k, 'lambda')
    # Distinct, strictly positive low items. Their sum vanishes as scale grows.
    tiny = [F(j, scale**2) for j in range(1, n*k+1)]
    row = [r]+[F(1)]*(n-1)+tiny
    rows = [row]*n
    scores = set()
    for queue in permutations(range(n)):
        bundles, classes = drafting(rows, k, queue, [])
        assert classes == [3]*n
        ef1, ratio = fairness(rows, bundles, k)
        assert ef1 == 1 and ratio <= (1+k*max(tiny))/r
        scores.add(ratio)
    assert len(scores) == 1
    return scores.pop()


def touched_draft(n, k, cls):
    # j=0 initially takes good 0, i=1 can displace her. Private agents fill out n.
    theta = F(k if cls == 1 else k+1)
    lam = F(5, 4)
    s = {1: theta+F(1, 1000), 2: lam+F(1, 1000), 3: F(1)}[cls]
    picks = {1: 0, 2: k-1, 3: k}[cls]
    h = s+picks
    bounds = [1/lam, theta/(theta+1), (lam+k-1)/(lam+k), F(k+1, k+2)]
    if cls in (1, 2):
        assert bounds[cls] == min(bounds)
    # Goods indexed in blocks: a, b, j's fillers, i's units, ECE goods.
    own_units = list(range(2+k, 2+k+picks))
    chunks = [F(1)]*floor(h)
    if h > floor(h):
        chunks.append(h-floor(h))
    tail = chunks+[F(1)]
    ece_start = 2+k+picks
    irow = [s, F(0)]+[F(0)]*k+[F(1)]*picks+tail
    jrow = [F(2), F(2)]+[F(1)]*k+[F(0)]*(picks+len(tail))
    # With no displacement, the smallest-index favorite rule picks a for i
    # and b for j. These choices realize the ties in the class-3 construction.
    rows = [jrow, irow]
    queue = [1, 0] if cls == 3 else [0, 1, 0]
    for dummy in range(n-2):
        # k+1 private goods protect the goods used in the two-agent trace.
        start = len(rows[0])
        for row in rows:
            row.extend([F(0)]*(k+1))
        rows.append([F(0)]*start+[F(2)]+[F(1)]*k)
        queue.append(dummy+2)
    trace = [(0, ece_start+t) for t in range(len(tail))]
    bundles, classes = drafting(rows, k, queue, trace, (theta, lam))
    assert classes[1] == cls and classes[0] == 3
    assert set(own_units) <= set(bundles[1])
    assert utility(rows[1], bundles[1]) == h
    assert fairness(rows, bundles, k) == (1, h/(h+1))
    return h/(h+1)


def pad_pnw(rows, n):
    for _ in range(n-len(rows)):
        size = len(rows[0])
        for row in rows:
            row.append(F(0))
        rows.append([F(0)]*size+[F(1)])
    return rows


def welfare(rows, bundles):
    p = prod(utility(row, b) for row, b in zip(rows, bundles))
    return p, sum(map(len, bundles))-len(rows)


def unique_global(rows, bundles, k):
    """Enumerate all positive-support allocations. Zero-owner placements are dominated."""
    n, m = len(rows), len(rows[0])
    options = [[-1]+[i for i in range(n) if rows[i][g] > 0] for g in range(m)]
    target = welfare(rows, bundles)
    assert target[0] > 0
    maxima = checked = 0
    for owners in product(*options):
        groups = [[] for _ in rows]
        for g, i in enumerate(owners):
            if i >= 0:
                groups[i].append(g)
        p, a = welfare(rows, groups)
        checked += 1
        if p:
            cmp = score_cmp(k, (p, a), target)
            assert cmp <= 0
            if cmp == 0:
                assert list(map(sorted, groups)) == list(map(sorted, bundles))
                maxima += 1
    assert maxima == 1
    return checked


def neighbors(rows, bundles):
    m = len(rows[0])
    for g in range(m):
        owner = next((i for i, b in enumerate(bundles) if g in b), -1)
        if owner >= 0 and len(bundles[owner]) == 1:
            continue
        for to in range(-1, len(rows)):
            if to == owner:
                continue
            cand = [b.copy() for b in bundles]
            if owner >= 0:
                cand[owner].remove(g)
            if to >= 0:
                cand[to].append(g)
            yield (g, owner, to), cand


def check_forced_pnw(n, k, scale, simple=False):
    if simple:
        assert k == 2
        b, H = F(11, 50), F(127, 100)
    else:
        # alpha_k = gamma_k - 1/k. Enclose using denominator scale.
        lower_alpha = F(gamma_floor(k, scale), scale)-F(1, k)
        b = 1-lower_alpha+F(1, scale)
        H = (1-k*b)/(k*b)-F(1, scale)
    x = 1-k*b
    assert x > b and H > 1 and gamma_sign(k, 1/(1-b)) > 0
    rows = pad_pnw([[F(1), H]+[F(0)]*k, [F(0), x]+[b]*k], n)
    if simple:
        rows[0][2:4] = [F(1,100), F(2,100)]
        rows[1][0] = F(1,50)
    private = [[k+2+t] for t in range(n-2)]
    # Certify the unique best singleton matching without pruning.
    start = [[0], [1]]+private
    best = prod(utility(r, gs) for r, gs in zip(rows, start))
    ties = 0
    for perm in permutations(range(len(rows[0])), n):
        value = prod(r[g] for r, g in zip(rows, perm))
        assert value <= best
        ties += value == best
    assert ties == 1
    # Check every subset of y goods, hence every reachable state and outgoing move.
    for length in range(k+1):
        for subset in combinations(range(2, 2+k), length):
            state = [[0], [1, *subset]]+private
            old = welfare(rows, state)
            improving = {move for move, cand in neighbors(rows, state)
                         if score_cmp(k, welfare(rows, cand), old) > 0}
            assert improving == {(g, -1, 1) for g in range(2, 2+k) if g not in subset}
            assert all(score_cmp(k, welfare(rows, cand), old) != 0 for _, cand in neighbors(rows, state))
    final = [[0], list(range(1, 2+k))]+private
    count = unique_global(rows, final, k)
    assert fairness(rows, final, k) == (1, 1/H)
    # The public solver must return this unique complete optimum, also on the
    # padded three- and four-agent inputs for both deletion counts.
    assert [sorted(bundle) for bundle in allocate(rows, k)] == final
    repaired = [[0, 1], list(range(2, 2+k))]+private
    assert fairness(rows, repaired, k) == (1, 1)
    assert score_cmp(k, welfare(rows, repaired), welfare(rows, final)) < 0
    return 1/H, count


def check_touched_pnw(n, k, scale):
    t = 2*k+1
    last = F(gamma_floor(k, scale), scale)-1
    assert gamma_sign(k, 1+last) < 0 and gamma_sign(k, 1+F(1, t)) < 0
    irow = [F(1)]+[F(0)]*k+[F(1, t)]*t+[last]
    jrow = [F(0), F(1)]+[F(0)]*(len(irow)-2)
    m2 = len(irow)
    rows = pad_pnw([irow, jrow], n)
    state = [[0], [1]]+[[g] for g in range(m2, len(rows[0]))]
    count = unique_global(rows, state, k)
    old = welfare(rows, state)
    assert all(score_cmp(k, welfare(rows, cand), old) <= 0 for _, cand in neighbors(rows, state))
    for g in range(2, m2):
        ece_insert(rows, state, 1, g)
    assert fairness(rows, state, k) == (1, 1/(1+last))
    return 1/(1+last), count


def binary_profile_check(n, m):
    """All binary profiles up to good permutations, with the first full EFX witness."""
    types = list(product((0, 1), repeat=n))
    allocations = list(product(range(n), repeat=m))
    checked = 0
    for columns in combinations_with_replacement(types, m):
        for allocation in allocations:
            own = [0]*n
            totals = [[0]*n for _ in range(n)]
            sizes = [0]*n
            for g, j in enumerate(allocation):
                sizes[j] += 1
                for i in range(n):
                    totals[i][j] += columns[g][i]
                own[j] += columns[g][j]
            # The least binary value is 1 iff every good has value 1 in this row.
            if all(own[i] >= totals[i][j]-int(totals[i][j] == sizes[j])
                   for i in range(n) for j in range(n)):
                break
        else:
            raise AssertionError(columns)
        checked += 1
    return checked


def interval_cmp(k, first, second):
    """Independent rational-interval comparison for the unrestricted exhaustive oracle."""
    p, a = first
    q, b = second
    if p == 0 or q == 0 or a == b:
        return (p > q) - (p < q)
    if b < a:
        return -interval_cmp(k, second, first)
    scale = 4
    while True:
        lo = F(gamma_floor(k, scale), scale)
        hi = lo + F(1, scale)
        if p*lo**(b-a) >= q:
            return 1
        if p*hi**(b-a) <= q:
            return -1
        scale *= 2


def check_solver():
    dense = [
        (2, [[19, 31, 13, 6, 11, 13, 8, 10, 9], [27, 11, 7, 8, 9, 15, 9, 4, 6]]),
        (2, [[5, 1, 3, 2, 9], [2, 7, 3, 5, 1], [5, 2, 6, 1, 1], [7, 3, 2, 2, 9]]),
        (3, [[7, 2, 6, 4, 1], [2, 1, 5, 3, 8], [9, 2, 2, 1, 7]]),
    ]
    for k, raw in dense:
        rows = [list(map(F, row)) for row in raw]
        n, m = len(rows), len(rows[0])
        target = welfare(rows, global_partial(rows, k))
        for owners in product(range(-1, n), repeat=m):
            state = [[g for g, j in enumerate(owners) if i == j] for i in range(n)]
            assert interval_cmp(k, welfare(rows, state), target) <= 0
        full = allocate(rows, k)
        ef1, ratio = fairness(rows, full, k)
        assert sorted(g for b in full for g in b) == list(range(m))
        assert ef1 == 1 and gamma_sign(k, 1/ratio) <= 0
        print(f'Kernel solver k={k} n={n} m={m}, unrestricted partial states={(n+1)**m}, complete EFkX={ratio}')
    for raw in ([[4,0,0,0],[9,0,0,0],[0,2,1,6]],
                [[4,0,0],[9,0,0],[6,0,0]], [[],[],[]], [[0,0],[0,0]]):
        rows = [list(map(F, row)) for row in raw]
        b = allocate(rows, 2)
        assert sorted(g for part in b for g in part) == list(range(len(rows[0])))
        assert fairness(rows, b, 2) == (1, 1)
    print('Deficient matching reduction: four regression profiles passed.')
    for k in (2, 3):
        assert gamma_sign(k, 1+F(1, 2*k-1)) > 0
        assert gamma_sign(k, 1+F(1, 2*k)) < 0
    row = [F(10000+j) for j in range(8)]
    rows = [row, row]
    best = welfare(rows, global_partial(rows, 2))
    maximizers = 0
    for owners in product((-1, 0, 1), repeat=8):
        bundles = [[g for g, owner in enumerate(owners) if i == owner] for i in (0,1)]
        comparison = interval_cmp(2, welfare(rows, bundles), best)
        assert comparison <= 0
        if comparison == 0:
            assert list(map(len, bundles)) == [4, 4]
            maximizers += 1
    assert maximizers
    print(f'Rank cutoff k=2 n=2: all {maximizers} maximizers use the rank-8 good (6561 partial assignments).')


def main():
    scale = 10000
    print('Exact arithmetic. For each score below EF1 = 1. D =', scale)
    for k in (2, 3):
        for n in (2, 3, 4):
            d = check_identical_draft(n, k, scale)
            touched = [touched_draft(n, k, c) for c in (1, 2, 3)]
            a, count_a = check_forced_pnw(n, k, scale)
            b, count_b = check_touched_pnw(n, k, scale)
            print(f'k={k} n={n}  draft canonical={d}  draft C1,C2,C3={",".join(map(str, touched))}')
            print(f'         PNW forced={a} (global states {count_a})  touched={b} (global states {count_b})')
    for n in (2, 3, 4):
        a, _ = check_forced_pnw(n, 2, scale, simple=True)
        assert a == F(100, 127) < F(4, 5)
        print(f'n={n} integer PNW example, unique global and forced local output: {a} < 4/5, EF1-preserving transfer gives 1')
    integer_rows = [[F(v) for v in row] for row in ((100,127,1,2), (1,28,11,11))]
    target = welfare(integer_rows, [[0], [1,2,3]])
    exact = winners = 0
    for owners in product((-1, 0, 1), repeat=4):
        b = [[g for g, owner in enumerate(owners) if owner == i] for i in (0, 1)]
        comparison = interval_cmp(2, welfare(integer_rows, b), target)
        assert comparison <= 0
        winners += comparison == 0
        if -1 not in owners:
            exact += fairness(integer_rows, b, 2) == (1, 1)
    assert winners == 1 and exact == 7
    print(f'Positive integer rows (100,127,1,2) and (1,28,11,11): 1 global optimum / 81 partial assignments, {exact} exact EF1+EF2X / 16 full assignments.')
    for n, m in [(2, 5), (3, 5)]:
        print(f'n={n} m={m} binary, profiles up to column permutations with complete EFX: {binary_profile_check(n,m)}')
    check_solver()
    print('All assertions passed.')


if __name__ == '__main__':
    main()
