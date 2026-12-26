"""Exact interval DP and independent brute-force check. Python 3.9+, no dependencies.
Labels are distinct subsets of the ring 0..p-1. The root is 0.
The objective is sum of nonnegative weights of dropped arcs minus label costs.
"""
from functools import lru_cache
from itertools import combinations, product
from random import Random
import json


def overlap(a, b):
    if a & b:
        return True
    seq = [i in a for i in sorted(a | b)]
    return sum(x != y for x, y in zip(seq, seq[1:] + seq[:1])) >= 4


def bad_intervals(p, parent):
    terminals = {0, *parent}
    def path(u):
        while u != 0:
            yield u
            u = parent[u]
        yield 0
    chains = {t: list(path(t)) for t in terminals}
    result = {}
    for v in terminals:
        outside = [t for t in terminals if v not in chains[t]]
        result[v] = (max((t for t in outside if t < v), default=-1) + 1,
                     min((t for t in outside if t > v), default=p) - 1,
                     len(chains[v]))
    return result


def thin_dp(p, parent, labels, costs, weights, alpha):
    """Return optimum, IDs of selected hyperlinks, and number of table entries."""
    bad = bad_intervals(p, parent)
    n = len(labels)
    w = {**weights, 0: 0}
    bill = [min(a - {0}) for a in labels]

    @lru_cache(None)
    def top(lo, hi):
        return max((v for v, (i,j,_) in bad.items() if i <= lo and hi <= j),
                   key=lambda v: bad[v][2])

    @lru_cache(None)
    def meet(i,j):
        return overlap(labels[i], labels[j])

    def items_with_vertex(v):
        return [i for i,a in enumerate(labels) if v in a]

    @lru_cache(None)
    def footprint(ids):
        return frozenset().union(*(labels[i] for i in ids))

    def summary(ids):
        u = footprint(ids)
        lo, hi = min(u), max(u)
        return (tuple(sorted(ids)),lo,hi,top(lo,hi) in u)

    @lru_cache(None)
    def left_boundary(state):
        return frozenset(i for ids,*_ in state for i in ids)

    def touch(i,l,h):
        return any(l <= x <= h for x in labels[i])

    def combine(st, lo, hi):
        # Blocks already connected in one child remain joined. Complete all
        # cross-child adjacencies. A closed block is charged exactly once.
        remaining = list(st)
        result = []
        charge = 0
        while remaining:
            part = [remaining.pop()]
            ids = set(part[0][0])
            while True:
                j = next((j for j, b in enumerate(remaining)
                          if any(meet(i,k) for i in ids for k in b[0])), None)
                if j is None:
                    break
                block = remaining.pop(j)
                ids.update(block[0])
                part.append(block)
            bot, end = min(b[1] for b in part), max(b[2] for b in part)
            z = top(bot,end)
            seen = any(flag and top(a,b) == z for _,a,b,flag in part)
            open_ids = tuple(i for i in sorted(ids)
                             if min(labels[i]) < lo or max(labels[i]) > hi)
            if open_ids:
                result.append((open_ids,bot,end,seen))
            elif seen:
                charge += w[z]
        return tuple(sorted(result)), charge

    table = {}
    for v in range(1,p):
        tab = {}
        incident = items_with_vertex(v)
        for k in range(min(alpha,len(incident))+1):
            for ids in combinations(incident,k):
                st = (summary(ids),) if ids else ()
                val = (w.get(v,0) if ids else 0) - sum(costs[i] for i in ids if bill[i] == v)
                tab[st] = (val, frozenset(ids))
        table[v,v] = tab
    for size in range(2,p):
        for l in range(1,p-size+1):
            h = l+size-1
            tab = {}
            for m in range(l,h):
                for s1,(v1,z1) in table[l,m].items():
                    b1 = left_boundary(s1)
                    shared = {i for i in b1 if touch(i,m+1,h)}
                    for s2,(v2,z2) in table[m+1,h].items():
                        b2 = left_boundary(s2)
                        if shared != {i for i in b2 if touch(i,l,m)}:
                            continue
                        st, deduction = combine(s1+s2,l,h)
                        if len(left_boundary(st)) > alpha:
                            continue
                        val = v1+v2-deduction
                        if st not in tab or tab[st][0] < val:
                            tab[st] = val,z1|z2
            table[l,h] = tab
    # All surviving boundary components meet 0; their root penalty is zero.
    val, ids = max(table[1,p-1].values(), key=lambda pair:pair[0])
    return val, ids, sum(map(len,table.values()))


def reference(p, parent, labels, costs, weights, alpha):
    """Use responsibility along root paths and every binary laminar tree.
    No overlap graph, summary, bad interval, or DP merger is used here."""
    full = (1 << len(labels))-1
    rows = {}
    owned = {v:[] for v in parent}
    for l in range(1,p):
        for h in range(l,p):
            cut = set(range(l,h+1))
            hit = sum(1 << i for i,a in enumerate(labels) if a & cut and a - cut)
            rows[l,h] = hit
            for v,u in parent.items():
                if v not in cut:
                    continue
                while u != 0 and u not in cut:
                    u = parent[u]
                if u == 0:
                    owned[v].append(hit)
    @lru_cache(None)
    def all_trees(l,h):
        if l == h:
            return [(rows[l,h],)]
        return [(rows[l,h],)+a+b for i in range(l,h)
                for a in all_trees(l,i) for b in all_trees(i+1,h)]
    possible = {}
    trees = all_trees(1,p-1)
    popcount = [bin(x).count("1") for x in range(full+1)]
    for mask in range(full+1):
        if not any(all(popcount[mask & cut] <= alpha for cut in tree) for tree in trees):
            continue
        possible[mask] = (sum(weights[v] for v in parent if all(mask & c for c in owned[v]))
                          - sum(d for i,d in enumerate(costs) if mask & (1 << i)))
    return possible


def run():
    rng = Random(20261225)
    stats = dict(instances=0, nonzero_optima=0, feasible_subsets=0,
                 subsets_examined=0, table_entries=0, mismatches=0)
    def check(p,parent,labels,costs,weights,alpha):
        labels = list(map(frozenset,labels))
        val, plan, size = thin_dp(p,parent,labels,costs,weights,alpha)
        truth = reference(p,parent,labels,costs,weights,alpha)
        best = max(truth.values())
        if val != best or truth.get(sum(1 << i for i in plan)) != val:
            raise AssertionError((p,parent,labels,costs,weights,alpha,val,plan,best))
        stats['instances'] += 1
        stats['nonzero_optima'] += int(best > 0)
        stats['feasible_subsets'] += len(truth)
        stats['subsets_examined'] += 1 << len(labels)
        stats['table_entries'] += size
        return val
    def bst(nodes,u):
        if not nodes:
            return {}
        j=rng.randrange(len(nodes))
        v=nodes[j]
        return {v:u, **bst(nodes[:j],v), **bst(nodes[j+1:],v)}
    # Full exchange from the paper (objective scaled by 2).
    assert check(5,{1:3,3:0,4:3},[(1,3),(0,2,4)],[6,9],{1:4,3:8,4:6},2)==3
    # The block rooted at 1 closes away from the top. Its lost reward is 9.
    assert check(4,{1:0,2:1,3:2},[(1,2)],[1],{1:9,2:3,3:5},1)==2
    assert check(5,{1:0,4:1},[(1,2),(2,3),(3,4)],[1,1,1],{1:3,4:8},2)==5
    labels4=[a for h in (2,3,4) for a in combinations(range(4),h)]
    for mask in range(1,8):
        ts=[i for i in range(1,4) if mask & (1 << (i-1))]
        for alpha in (1,2,3):
            check(4,bst(ts,0),labels4,[rng.randrange(5) for _ in labels4],
                  {i:rng.randrange(12) for i in ts},alpha)
    for _ in range(320):
        p=rng.randrange(3,8)
        ts=sorted(rng.sample(range(1,p),rng.randrange(1,p)))
        pool=[a for h in range(2,min(p,5)+1) for a in combinations(range(p),h)]
        labels=rng.sample(pool,rng.randint(1,min(9,len(pool))))
        check(p,bst(ts,0),labels,[rng.randrange(7) for _ in labels],
              {i:rng.randrange(16) for i in ts},rng.randrange(1,4))
    stats["seed"] = 20261225
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print(json.dumps(run(), indent=2))
