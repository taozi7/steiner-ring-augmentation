"""Independent checks for the initial special tree and tight instances.
Prices are exact integers or +infinity. Only the oracle uses an interval DP.
"""
from functools import lru_cache
from itertools import product, combinations
import json
from math import inf
from random import Random


def initialize(costs):
    k=len(costs)
    @lru_cache(None)
    def dp(l,h,par):
        if l>h:
            return 0
        assert par in (l-1,h+1)
        return min(costs[par][u]+dp(l,u-1,u)+dp(u+1,h,u)
                   for u in range(l,h+1))
    return dp(1,k-1,0)


def special_parent_maps(k):
    # All possible non-self parents. No interval or BST hypothesis is used.
    choices=[[p for p in range(k) if p!=v] for v in range(1,k)]
    for parents in product(*choices):
        arcs=[(p,v) for v,p in enumerate(parents,1)]
        visited={0}
        for _ in range(k-1):
            visited.update(v for p,v in arcs if p in visited)
        if len(visited)<k:
            continue
        if len({(p,v>p) for p,v in arcs})<k-1:
            continue
        pairs=[sorted(e) for e in arcs]
        if any(l<a<h<b or a<l<b<h for (l,h),(a,b) in combinations(pairs,2)):
            continue
        yield arcs


def close(d):
    for k in range(len(d)):
        for row in d:
            if row[k]<inf:
                for j,v in enumerate(d[k]):
                    if row[k]+v<row[j]:
                        row[j]=row[k]+v


def tight_prices(t, subdivided, root, direction):
    step=2 if subdivided else 1
    n=step*t
    s=n
    def position(vertex):
        return ((vertex-root)*direction*step)%n
    d=[[0 if i==j else inf for j in range(n+1)] for i in range(n+1)]
    for i in range(t):
        u=position(i)
        d[u][s]=d[s][u]=2*t
        if i>0:
            v=position(i-1)
            d[v][u]=d[u][v]=3*t-2
    close(d)
    a=[[0 if i==j else inf for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            if i!=j and d[i][j]<inf:
                for tail in range(i,j,1 if i<j else -1):
                    a[tail][j]=min(a[tail][j],d[i][j])
    close(a)
    return [[a[i*step][j*step] for j in range(t)] for i in range(t)]


def run():
    seed=20261226
    rng=Random(seed)
    counts=[]
    comparisons=0
    for k in range(2,8):
        trees=list(special_parent_maps(k))
        counts.append(len(trees))
        for rep in range(50):
            costs=[[inf if i==j or rep==0 or rng.randrange(8)==0 else rng.randrange(0,18)
                    for j in range(k)] for i in range(k)]
            brute=min(sum(costs[p][v] for p,v in arcs) for arcs in trees)
            assert initialize(costs)==brute
            comparisons+=1
    assert counts==[1,2,5,14,42,132]
    tight_cases=0
    for t in range(5,10):
        for root in range(t):
            for direction in (-1,1):
                for subdivided in (False,True):
                    costs=tight_prices(t,subdivided,root,direction)
                    assert min(costs[i][j] for i in range(t) for j in range(t) if i!=j)==3*t-2
                    assert initialize(costs)==(t-1)*(3*t-2)
                    tight_cases+=1
    return dict(seed=seed,price_tables=comparisons,tree_counts_k2_to_k7=counts,
                tight_root_direction_subdivision_cases=tight_cases,mismatches=0)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print(json.dumps(run(),indent=2))
