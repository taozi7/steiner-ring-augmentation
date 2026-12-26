"""Exact enumeration certificate for the path/star family. No floating point."""
from fractions import Fraction
import json
from math import inf

def required_cuts(p, n, edges, parent):
    """Independent oracle: assign intervals by walking actual root paths.

    Each lifted cut becomes a bit mask of all original links crossing it.
    No geometric overlap test, bad interval, Steiner DP or min-cut is used.
    """
    cuts = {v: set() for v in parent}
    paths = {}
    for t in parent:
        v, path = t, []
        while v:
            path.append(v)
            v = parent[v]
        paths[t] = path[::-1]
    for i in range(1, p):
        for j in range(i, p):
            responsible = {next(v for v in path if i <= v <= j)
                           for t, path in paths.items() if i <= t <= j}
            if not responsible:
                continue
            assert len(responsible) == 1
            head = responsible.pop()
            for ext in range(1 << (n-p)):
                side = (((1 << (j+1))-1) ^ ((1 << i)-1)) | (ext << p)
                crossing = sum(1 << h for h, (a, b, _) in enumerate(edges)
                               if ((side >> a) ^ (side >> b)) & 1)
                cuts[head].add(crossing)
    return cuts


def check_barrier():
    """Independent optimum for each deletion set on path plus star, in units 1/(2t)."""
    runs = []
    for t in range(5, 10):
        scale = 2*t
        price = 3*t-2
        parent = {i: i-1 for i in range(1,t)}
        edges = [(i-1,i,price) for i in parent] + [(i,t,scale) for i in range(t)]
        cuts = required_cuts(t,t+1,edges,parent)
        best = [inf]*(1 << (t-1))
        for chosen in range(1 << len(edges)):
            mask = 0
            for v, family in cuts.items():
                if all(chosen & cut for cut in family):
                    mask |= (1 << (v-1))
            a = bin(chosen & ((1 << (t-1))-1)).count("1")
            b = bin(chosen >> (t-1)).count("1")
            best[mask] = min(best[mask], price*a + scale*b)
        for j in range(t-1):
            for mask in range(len(best)):
                best[mask] = min(best[mask],best[mask | (1 << j)])
        for mask, value in enumerate(best):
            h = bin(mask).count("1")
            assert value == min(price*h, scale*(h+1))
            assert h == 0 or 2*price*h < 3*value
        assert best[-1] == t*scale
        runs.append(dict(ring=t, opt=t, ratio=str(Fraction(price*(t-1), t*scale)),
                         nonempty_masks=len(best)-1, edge_subsets=1 << len(edges)))
    return runs



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print(json.dumps(check_barrier(),indent=2))
