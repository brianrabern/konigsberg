# ruff: noqa
"""Search for a minimal clique bundle with n outside vertices (n >= 10), one pattern of Q-A0 edges at a time.

Q = K5 (vertices n..n+4), A0 = 0..n-1.  Conditions (docs/TOWARD_BK9.md, sections 20-22):
  * each q has 4 or 5 neighbours in A0; all degrees <= 9; degrees in A0 + T <= 7 for every triple T of Q;
  * A0 + any pair of Q is 6-colourable; A0 + any triple is not; no K7;
  * minimal form: for every triple T there is a 7-critical F_T inside A0 + T through T with at least 13
    vertices, so at most n - 10 vertices of A0 lie outside F_T (variables y[T][a]); every vertex of F_T has
    at least six neighbours in F_T; every vertex of A0 lies in some F_T.
Usage: python3 bundle_general.py n patterns.pkl out.log tlimit part nparts
"""
import sys, itertools, time, json, pickle
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc, EncType
import networkx as nx

TRIPLES = [frozenset(t) for t in itertools.combinations(range(5), 3)]
PAIRS = list(itertools.combinations(range(5), 2))


def dmax(k):
    return min(9 - k, 7 - min(k, 3))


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


def run(n, nb, tlimit, k7free=True):
    A = list(range(n)); cap = n - 10
    k = [len(nb[a]) for a in A]
    e = {}
    for q, (u, v) in enumerate(itertools.combinations(A, 2)):
        e[(u, v)] = q + 1
    E = lambda u, v: e[(u, v)] if u < v else e[(v, u)]
    top = [len(e)]
    cnf = []

    def new():
        top[0] += 1
        return top[0]

    def card(lits, bound, kind, guard=None):
        if kind == 'ge' and bound <= 0:
            return
        if kind == 'ge' and bound > len(lits):
            cnf.append([guard] if guard else [])
            return
        f = CardEnc.atmost if kind == 'le' else CardEnc.atleast
        c = f(lits=lits, bound=bound, top_id=top[0], encoding=EncType.seqcounter)
        top[0] = max(top[0], c.nv)
        for cl in c.clauses:
            cnf.append(cl + ([guard] if guard else []))

    for a in A:
        d = [E(a, b) for b in A if b != a]
        card(d, dmax(k[a]), 'le'); card(d, 6 - min(k[a], 3), 'ge')
    if k7free:
        for u, v in itertools.combinations(A, 2):
            if k[u] == 5 and k[v] == 5:
                cnf.append([-e[(u, v)]])
    y = {(t, a): new() for t in range(10) for a in A}
    for a in A:
        cnf.append([-y[(t, a)] for t in range(10)])              # a lies in some F_T
    Nq = [[a for a in A if i in nb[a]] for i in range(5)]
    for t, T in enumerate(TRIPLES):
        ys = [y[(t, a)] for a in A]
        if cap == 0:
            for l in ys: cnf.append([-l])
        else:
            card(ys, cap, 'le')
        for i in T:                                              # q_i keeps at least four neighbours in F_T
            card([y[(t, a)] for a in Nq[i]], len(Nq[i]) - 4, 'le')
        for a in A:                                              # a in F_T  =>  at least six neighbours in F_T
            zs = []
            for b in A:
                if b == a: continue
                z = new(); zs.append(z)
                cnf.append([-z, E(a, b)]); cnf.append([-z, -y[(t, b)]])
            card(zs, 6 - len(nb[a] & T), 'ge', guard=y[(t, a)])
    for (i, j) in PAIRS:                                         # A0 + {q_i, q_j} is 6-colourable
        x = {}
        for v in A:
            for c in range(6): x[(v, c)] = new()
            cnf.append([x[(v, c)] for c in range(6)])
            if i in nb[v]: cnf.append([-x[(v, 0)]])
            if j in nb[v]: cnf.append([-x[(v, 1)]])
        for (u, v), ev in e.items():
            for c in range(6): cnf.append([-ev, -x[(u, c)], -x[(v, c)]])
    S = Cadical153(bootstrap_with=cnf)
    t0 = time.time(); it = 0
    while True:
        if time.time() - t0 > tlimit:
            S.delete(); return 'TIME', it, None
        if not S.solve():
            S.delete(); return 'UNSAT', it, None
        it += 1; m = S.get_model()
        adj = {v: set() for v in range(n + 5)}
        for (u, v), ev in e.items():
            if m[ev - 1] > 0: adj[u].add(v); adj[v].add(u)
        for v in A:
            for i in nb[v]: adj[v].add(n + i); adj[n + i].add(v)
        for i, j in PAIRS: adj[n + i].add(n + j); adj[n + j].add(n + i)
        bad = False
        if k7free:
            G = nx.Graph(); G.add_nodes_from(adj); G.add_edges_from((u, v) for u in adj for v in adj[u] if u < v)
            for cq in nx.find_cliques(G):
                if len(cq) >= 7:
                    for sub in itertools.combinations(sorted(cq), 7):
                        S.add_clause([-e[(u, v)] for u, v in itertools.combinations([w for w in sub if w < n], 2)])
                    bad = True
        for t, T in enumerate(TRIPLES):
            verts = A + [n + i for i in sorted(T)]
            col = colouring(adj, verts)
            if col is not None:
                S.add_clause([e[(u, v)] for u, v in itertools.combinations(A, 2) if col[u] == col[v] and v not in adj[u]])
                bad = True; continue
            X = [a for a in A if m[y[(t, a)] - 1] > 0]
            if X:
                rest = [a for a in A if a not in X]
                col = colouring(adj, rest + [n + i for i in sorted(T)])
                if col is not None:
                    S.add_clause([-y[(t, a)] for a in X] +
                                 [e[(u, v)] for u, v in itertools.combinations(rest, 2) if col[u] == col[v] and v not in adj[u]])
                    bad = True
        if not bad:
            S.delete()
            return 'SAT', it, sorted((u, v) for u in adj for v in adj[u] if u < v)


def expand(n0, vec, types):
    nb = []
    for c, Sx in zip(vec, types):
        nb += [frozenset(Sx)] * c
    nb.sort(key=lambda s: (-len(s), sorted(s)))
    return nb + [frozenset()] * n0


if __name__ == "__main__":
    n = int(sys.argv[1]); types, P = pickle.load(open(sys.argv[2], "rb"))
    out = open(sys.argv[3], "a"); tlimit = float(sys.argv[4]); part = int(sys.argv[5]); nparts = int(sys.argv[6])
    cnt = {'UNSAT': 0, 'TIME': 0, 'SAT': 0}; t0 = time.time(); mine = [q for q in range(len(P)) if q % nparts == part]
    print(f"n={n}: {len(P)} patterns, this process takes {len(mine)}", file=out, flush=True)
    for done, q in enumerate(mine):
        n0, vec = P[q]
        r, it, edges = run(n, expand(n0, vec, types), tlimit); cnt[r] += 1
        if r != 'UNSAT' or done % 50 == 0:
            print(f"pattern {q}: {r} after {it} candidates; done {done + 1}/{len(mine)}; totals {cnt}; t={time.time() - t0:.0f}s", file=out, flush=True)
        if r != 'UNSAT':
            print("PATTERN " + json.dumps([n0, list(vec)]), file=out, flush=True)
        if edges:
            print("EDGES " + json.dumps(edges), file=out, flush=True)
    print(f"DONE totals {cnt} t={time.time() - t0:.0f}s", file=out, flush=True)
