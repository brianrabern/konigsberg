# ruff: noqa
"""Search for a minimal clique bundle with n outside vertices (n >= 10) in one solver instance.

Q = K5 (vertices n..n+4), A0 = 0..n-1.  Unknowns: edges inside A0 (e), edges between Q and A0 (g).
Conditions (docs/TOWARD_BK9.md, sections 20-22):
  * each q has 4 or 5 neighbours in A0; all degrees <= 9; degrees in A0 + T <= 7 for every triple T of Q;
  * A0 + any pair of Q is 6-colourable; A0 + any triple is not; no K7;
  * minimal form: for every triple T a 7-critical F_T inside A0 + T through T with at least 13 vertices, so at
    most n - 10 vertices of A0 lie outside F_T (variables y[T][a]); every vertex of F_T has at least six
    neighbours in F_T; every vertex of A0 lies in some F_T.
Symmetry: the 5 x n matrix g has its rows and its columns in lexicographic order (always achievable).
Usage: python3 bundle_flat.py n out.log|- tlimit [k0 [r1]]
  k0 (optional, 1..5): only the case where the first vertex of A0 (the lexicographically largest row) sees exactly
  the first k0 clique vertices; the five cases together cover everything.
  r1 (optional, five characters 0/1): the second row of the Q-A0 matrix (which clique vertices the second vertex
  of A0 sees).  With the first row 1^k0 0^(5-k0), the row and column orders leave: r1 = 1^j 0^(5-j) for k0 = 5;
  r1 = 1^j 0^(4-j) b with b free (b = 0 if j = 4) for k0 = 4.
"""
import sys, itertools, time, json
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
import networkx as nx

import os
NQ = int(os.environ.get('BUNDLE_NQ', '5'))   # 5 = the bundle; 3 = positive control (a solution exists)
TRIPLES = [tuple(t) for t in itertools.combinations(range(NQ), 3)]
PAIRS = list(itertools.combinations(range(NQ), 2))


def colouring(adj, verts):
    idx = {v: q for q, v in enumerate(verts)}
    X = lambda v, c: idx[v] * 6 + c + 1
    cl = [[X(v, c) for c in range(6)] for v in verts]
    for u, v in itertools.combinations(verts, 2):
        if v in adj[u]:
            for c in range(6):
                cl.append([-X(u, c), -X(v, c)])
    with Glucose4(bootstrap_with=cl) as s2:
        if not s2.solve():
            return None
        mm = set(l for l in s2.get_model() if l > 0)
    return {v: next(c for c in range(6) if X(v, c) in mm) for v in verts}


def search(n, tlimit, k7free=True, log=None, k0=None, r1=None):
    A = list(range(n)); cap = n - 10
    top = [0]; cnf = []

    def new():
        top[0] += 1
        return top[0]

    e = {(u, v): new() for u, v in itertools.combinations(A, 2)}
    g = {(i, a): new() for i in range(NQ) for a in A}

    def E(u, v):
        if u > v: u, v = v, u
        if v < n: return e[(u, v)]
        if u < n: return g[(v - n, u)]
        return None

    def card(lits, bound, kind, guard=None):
        if kind == 'ge' and bound <= 0: return
        f = CardEnc.atmost if kind == 'le' else CardEnc.atleast
        c = f(lits=lits, bound=bound, top_id=top[0], encoding=EncType.seqcounter)
        top[0] = max(top[0], c.nv)
        for cl in c.clauses: cnf.append(cl + ([guard] if guard else []))

    def lex_ge(X, Y):
        s = None
        for x, yv in zip(X, Y):
            if s is None:
                cnf.append([x, -yv]); s2 = new()
                cnf.append([-x, -yv, s2]); cnf.append([x, yv, s2])
            else:
                cnf.append([-s, x, -yv]); s2 = new()
                cnf.append([-s, -x, -yv, s2]); cnf.append([-s, x, yv, s2])
            s = s2

    for i in range(NQ):
        col = [g[(i, a)] for a in A]
        card(col, 5, 'le'); card(col, 4, 'ge')
    if k0 is not None:
        for i in range(NQ): cnf.append([g[(i, 0)] if i < k0 else -g[(i, 0)]])
    if r1 is not None:
        for i in range(NQ): cnf.append([g[(i, 1)] if r1[i] == '1' else -g[(i, 1)]])
    for i in range(NQ - 1): lex_ge([g[(i, a)] for a in A], [g[(i + 1, a)] for a in A])
    for a in range(n - 1): lex_ge([g[(i, a)] for i in range(NQ)], [g[(i, a + 1)] for i in range(NQ)])
    for a in A:
        d = [E(a, b) for b in A if b != a]
        card(d + [g[(i, a)] for i in range(NQ)], 9, 'le')
        for T in TRIPLES: card(d + [g[(i, a)] for i in T], 7, 'le')
    if k7free and NQ == 5:
        for u, v in itertools.combinations(A, 2):
            cnf.append([-e[(u, v)]] + [-g[(i, u)] for i in range(5)] + [-g[(i, v)] for i in range(5)])
    y = {(t, a): new() for t in range(len(TRIPLES)) for a in A}
    for a in A: cnf.append([-y[(t, a)] for t in range(len(TRIPLES))])
    for t, T in enumerate(TRIPLES):
        ys = [y[(t, a)] for a in A]
        if cap == 0:
            for l in ys: cnf.append([-l])
        else:
            card(ys, cap, 'le')
        for i in T:
            zs = []
            for a in A:
                z = new(); zs.append(z); cnf.append([-z, g[(i, a)]]); cnf.append([-z, -y[(t, a)]])
            card(zs, 4, 'ge')
        for a in A:
            zs = [g[(i, a)] for i in T]
            for b in A:
                if b == a: continue
                z = new(); zs.append(z); cnf.append([-z, E(a, b)]); cnf.append([-z, -y[(t, b)]])
            card(zs, 6, 'ge', guard=y[(t, a)])
    for (i, j) in PAIRS:
        x = {}
        for v in A:
            for c in range(6): x[(v, c)] = new()
            cnf.append([x[(v, c)] for c in range(6)])
            cnf.append([-g[(i, v)], -x[(v, 0)]]); cnf.append([-g[(j, v)], -x[(v, 1)]])
        for (u, v), ev in e.items():
            for c in range(6): cnf.append([-ev, -x[(u, c)], -x[(v, c)]])
    S = Cadical153(bootstrap_with=cnf)
    t0 = time.time(); it = 0
    while True:
        if time.time() - t0 > tlimit: return 'TIME', it, None
        if not S.solve(): return 'UNSAT', it, None
        it += 1; m = S.get_model(); val = lambda l: m[l - 1] > 0
        adj = {v: set() for v in range(n + NQ)}
        for (u, v), ev in e.items():
            if val(ev): adj[u].add(v); adj[v].add(u)
        for (i, a), gv in g.items():
            if val(gv): adj[a].add(n + i); adj[n + i].add(a)
        for i, j in PAIRS: adj[n + i].add(n + j); adj[n + j].add(n + i)
        bad = False
        if k7free:
            G = nx.Graph(); G.add_nodes_from(adj); G.add_edges_from((u, v) for u in adj for v in adj[u] if u < v)
            for cq in nx.find_cliques(G):
                if len(cq) >= 7:
                    for sub in itertools.combinations(sorted(cq), 7):
                        S.add_clause([-E(u, v) for u, v in itertools.combinations(sub, 2) if E(u, v) is not None])
                    bad = True
        for t, T in enumerate(TRIPLES):
            qs = [n + i for i in T]
            col = colouring(adj, A + qs)
            if col is not None:
                S.add_clause([E(u, v) for u, v in itertools.combinations(A + qs, 2)
                              if col[u] == col[v] and E(u, v) is not None])
                bad = True; continue
            X = [a for a in A if val(y[(t, a)])]
            if X:
                rest = [a for a in A if a not in X] + qs
                col = colouring(adj, rest)
                if col is not None:
                    S.add_clause([-y[(t, a)] for a in X] + [E(u, v) for u, v in itertools.combinations(rest, 2)
                                                           if col[u] == col[v] and E(u, v) is not None])
                    bad = True
        if log and it % 500 == 0:
            print(f"  n={n} candidates={it} t={time.time() - t0:.0f}s", file=log, flush=True)
        if not bad:
            return 'SAT', it, sorted((u, v) for u in adj for v in adj[u] if u < v)


if __name__ == "__main__":
    n = int(sys.argv[1]); out = sys.stdout if sys.argv[2] == "-" else open(sys.argv[2], "a"); t0 = time.time()
    k0 = int(sys.argv[4]) if len(sys.argv) > 4 else None
    r1 = sys.argv[5] if len(sys.argv) > 5 else None
    r, it, edges = search(n, float(sys.argv[3]), log=out, k0=k0, r1=r1)
    print(f"RESULT n={n} NQ={NQ} k0={k0} r1={r1}: {r} after {it} candidates, {time.time() - t0:.0f}s", file=out, flush=True)
    if edges: print("EDGES " + json.dumps(edges), file=out, flush=True)
