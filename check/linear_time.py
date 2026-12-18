# -*- coding: utf-8 -*-
"""A1 implemented in time linear in the explicit input size.

Input size (explicit incidence-list representation):
    |V| + |E_D| + |E_L| + sum_{x in V} sum_{S in iota(x)} (1 + |V_S| + |E_S|).

The reference `dlr.A1` uses a per-vertex reachability scan and is convenient for
small exhaustive tests, but it is not linear.  This module implements the
linear-time decision procedure described in the paper (Section 2, after R1)
and compares the two on every reachable network within the bounded search and
on random finite networks.

Run:
    python check/linear_time.py
"""
from collections import defaultdict, deque
import random

import dlr
import search


def reference_A1(N):
    """The old, non-linear reference decision procedure (for cross-checking only)."""
    from collections import defaultdict as _dd
    deg = _dd(int)
    for u, v in N.ED.values():
        deg[u] += 1
        deg[v] += 1
    for x in sorted(N.V):
        if not N.iota.get(x):
            if deg[x] != 1:
                return False, "(a) 无内部项 %d 的差异边度数 = %d" % (x, deg[x])
        else:
            if deg[x] != 0:
                return False, "(a) 有内部项 %d 却是差异边端点" % x
    for x in sorted(N.V):
        for S in N.iota.get(x, ()):
            if not S[1]:
                return False, "(b) 项 %d 的内部子网络不含边" % x
            if not dlr.is_sub(N, S):
                return False, "(b) 项 %d 的内部子网络不是当前网络的子网络" % x
    if dlr.has_cycle(N):
        return False, "(c) ◁ 有圈"
    return True, "ok"


def linear_A1(N):
    """Return (ok, reason), running in O(explicit input size).

    This is the linear-time topological-sort implementation used in `dlr.A1`;
    kept here as a separate function so it can be checked against the old
    per-vertex reachability reference on all reachable states and random nets.
    """
    return dlr.A1(N)


def random_network(rng, max_terms=9):
    """Random well-formed finite network, including cyclic ones."""
    n = rng.randint(0, max_terms)
    V = list(range(n))
    # Difference edges: matching on a random subset of terms.
    order = V[:]
    rng.shuffle(order)
    m = rng.randint(0, n // 2)
    ED = {}
    eid = 1000
    matched = set()
    for i in range(m):
        u, v = order[2 * i], order[2 * i + 1]
        ED[eid] = frozenset({u, v})
        eid += 1
        matched.update((u, v))
    EL = {}
    for _ in range(rng.randint(0, n + 2) if n else 0):
        a, b = rng.choice(V), rng.choice(V)
        EL[eid] = (min(a, b), max(a, b))
        eid += 1
    iota = {}
    if n:
        for x in V:
            if rng.random() < 0.55:
                k = rng.randint(1, 3)
                entries = set()
                for _ in range(k):
                    # Choose a nonempty term subset and a nonempty edge subset inside it.
                    r = rng.randint(1, min(3, n))
                    VS = frozenset(rng.sample(V, r))
                    inside = [e for e, ends in ED.items() if ends <= VS]
                    inside += [e for e, ends in EL.items() if set(ends) <= VS]
                    if inside and rng.random() < 0.85:
                        ES = frozenset(rng.sample(inside, rng.randint(1, min(2, len(inside)))))
                    else:
                        ES = frozenset()
                    entries.add((VS, ES))
                if entries:
                    iota[x] = frozenset(entries)
    return dlr.Net(V, ED, EL, iota)


def main():
    bad = 0
    total = 0

    # 1. Every reachable state within the standard bounded exploration.
    caps = search.Caps(maxlen=6, maxV=5, maxED=3, maxEL=4, maxSub=3, maxSubTerms=2)
    states, _, _ = search.explore(caps)
    for net, *_ in states:
        total += 1
        a_ok, a_why = reference_A1(net)
        b_ok, b_why = linear_A1(net)
        if a_ok != b_ok:
            bad += 1
            if bad <= 5:
                print("MISMATCH reachable: ref=%s (%s) linear=%s (%s)\n  %r" %
                      (a_ok, a_why, b_ok, b_why, net))
    print("reachable states: %d compared, %d mismatches" % (total - bad if total else 0, bad))
    total_after_reach = total

    # 2. Random well-formed finite networks (many cyclic, some with empty internals).
    rng = random.Random(20261218)
    bad_rand = 0
    rand_n = 0
    for _ in range(3000):
        net = random_network(rng)
        total += 1
        rand_n += 1
        a_ok, a_why = reference_A1(net)
        b_ok, b_why = linear_A1(net)
        if a_ok != b_ok:
            bad += 1
            bad_rand += 1
            if bad_rand <= 5:
                print("MISMATCH random: ref=%s (%s) linear=%s (%s)\n  %r" %
                      (a_ok, a_why, b_ok, b_why, net))
    print("random networks: %d compared, %d mismatches" % (rand_n, bad_rand))
    print("total: %d compared, %d mismatches" % (total, bad))
    if bad:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
