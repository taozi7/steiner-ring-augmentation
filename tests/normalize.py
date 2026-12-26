"""Small-instance verification of the constructive normalization.
Checks the deletion formula, tree structure, and supports for lifted cuts.
No solver required. Failure raises AssertionError; run without -O.
"""
from itertools import combinations
from functools import lru_cache
import random, json

@lru_cache(None)
def bst_trees(vertices):
    if not vertices:
        return ((None, ()),)
    result = []
    for k, root in enumerate(vertices):
        for left, le in bst_trees(vertices[:k]):
            for right, re in bst_trees(vertices[k+1:]):
                edges = le + re
                if left is not None:
                    edges += ((root, left),)
                if right is not None:
                    edges += ((root, right),)
                result.append((root, edges))
    return tuple(result)

def trees(terminals):
    for root, edges in bst_trees(tuple(t for t in terminals if t)):
        yield tuple(sorted(edges + ((0, root),)))

def enters(a, C):
    return a[0] not in C and a[1] in C

class Normalizer:
    def __init__(self, n, terminals):
        self.n = n
        self.R = set(terminals)
        self.cuts = [frozenset(range(l,h+1)) for l in range(1,n) for h in range(l,n)
                     if set(range(l,h+1)) & self.R]
        self.cover = {(u,v):sum(1<<i for i,C in enumerate(self.cuts) if enters((u,v),C))
                      for u in range(n) for v in range(n) if u!=v}
        self.all_cuts = (1<<len(self.cuts))-1

    def feasible(self, arcs):
        covered = 0
        for a in arcs:
            covered |= self.cover[a]
        return covered == self.all_cuts

def local_root(n, R, F, A):
    children={v:[] for v in R}
    for u,v in F:
        children[u].append(v)
    descendants={}
    def rec(v):
        ds={v}
        for u in children[v]:
            ds.update(rec(u))
        descendants[v]=ds
        return ds
    rec(0)
    bad={}
    for v in R:
        outsiders=set(R)-descendants[v]
        lo=max([-1]+[u for u in outsiders if u<v])
        hi=min([n]+[u for u in outsiders if u>v])
        bad[v]=set(range(lo+1,hi))
    candidates=[v for v in R if set(A)<=bad[v]]
    w=min(candidates,key=lambda v:len(bad[v]))
    assert min(A)<=w<=max(A)
    assert set(A)&set(R)<=descendants[w]
    return w

def intersect(A,B):
    A=set(A); B=set(B)
    if A&B:
        return True
    seq=[v in A for v in sorted(A|B)]
    return sum(seq[i]!=seq[(i+1)%len(seq)] for i in range(len(seq)))>=4

def ordered_cycle(arcs):
    outgoing={u:(u,v,t) for u,v,t in arcs}
    assert len(outgoing)==len(arcs)
    result=[]; u=min(outgoing); start=u
    while True:
        a=outgoing[u]; result.append(a); u=a[1]
        if u==start:
            break
        assert len(result)<=len(arcs)
    assert len(result)==len(arcs)
    return result

def simplify_walk(walk):
    for i,a in enumerate(walk):
        assert a[1]==walk[(i+1)%len(walk)][0]
    seen=set(); marks=[]
    for i,(u,v,t) in enumerate(walk):
        if u not in seen:
            marks.append(i); seen.add(u)
    out=[]
    for j,i in enumerate(marks):
        end=marks[j+1] if j+1<len(marks) else len(walk)
        token=0
        for a in walk[i:end]:
            assert not token&a[2]
            token|=a[2]
        out.append((walk[i][0],walk[end%len(walk)][0],token))
    return ordered_cycle(out)

def merge(C1,C2):
    S={a[0] for a in C1}; A={a[0] for a in C2}
    assert intersect(S,A)
    if S&A:
        v=min(S&A)
        i=next(i for i,a in enumerate(C1) if a[0]==v)
        j=next(i for i,a in enumerate(C2) if a[0]==v)
        return simplify_walk(C1[i:]+C1[:i]+C2[j:]+C2[:j])
    for i,(u,v,t1) in enumerate(C1):
        for j,(a,b,t2) in enumerate(C2):
            if min(u,v)<a<max(u,v) and min(a,b)<u<max(a,b):
                out=C1[:i]+C1[i+1:]+C2[:j]+C2[j+1:]+[(a,v,t1),(u,b,t2)]
                return ordered_cycle(out)
    raise AssertionError(('no mutual shortening merge',C1,C2))

def blocks(sets):
    todo=set(range(len(sets))); result=[]
    while todo:
        part={min(todo)}; todo-=part
        while True:
            add={j for j in todo if any(intersect(sets[i],sets[j]) for i in part)}
            if not add:
                break
            part|=add; todo-=add
        result.append(sorted(part))
    return result

def drop_multiple(F, sets, cuts):
    parent={v:u for u,v in F}; result=[]
    for a in F:
        ancestors=[]; u=a[0]
        while u:
            ancestors.append((parent[u],u)); u=parent[u]
        resp=[C for C in cuts if enters(a,C) and not any(enters(b,C) for b in ancestors)]
        if all(any(C&set(A) and set(A)-C for A in sets) for C in resp):
            result.append(a)
    return result

def construct(n,R,F,orders,physical=False):
    solver=Normalizer(n,R); sets=[set(A) for A in orders]
    drop=drop_multiple(F,sets,solver.cuts)
    old=[(u,v,1<<i) for i,(u,v) in enumerate(F) if (u,v) not in drop]
    token_owners={i:{('old',i)} for i in range(len(F))}
    physical_edge={('old',i):a for i,a in enumerate(F)}
    cycles=[]; nexttoken=len(F)
    for j,A in enumerate(orders):
        cyc=[]
        for i,u in enumerate(A):
            v=A[(i+1)%len(A)]
            cyc.append((u,v,1<<nexttoken))
            token_owners[nexttoken]={('new',j,u),('new',j,v)}
            nexttoken+=1
            physical_edge[('new',j,u)]=(n+j,u)
        cycles.append(cyc)
    all_tokens=(1<<nexttoken)-1
    original_counts={}
    def owners(t):
        out=set(); i=0
        while t:
            if t&1:
                out.update(token_owners[i])
            i+=1; t>>=1
        return out
    for a in old+sum(cycles,[]):
        for f in owners(a[2]):
            original_counts[f]=original_counts.get(f,0)+1
    def check(arcs):
        # An arbitrary subset of concrete links crossing a lift is insufficient:
        # every entering arc must be certified by its own support.
        if physical:
            for cut in solver.cuts:
                entering=[owners(mask) for u,v,mask in arcs if v in cut and u not in cut]
                assert entering
                for side in range(1<<len(orders)):
                    X=set(cut)|{n+j for j in range(len(orders)) if side & (1<<j)}
                    for qs in entering:
                        assert any((a in X)!=(b in X) for a,b in (physical_edge[f] for f in qs))

        assert solver.feasible([(u,v) for u,v,t in arcs]), ('infeasible',n,R,F,orders,arcs)
        used=0
        for u,v,t in arcs:
            assert not used&t, ('copied source token',arcs)
            used|=t
        assert not used&~all_tokens
    check(old+sum(cycles,[]))
    parts=blocks(sets); merged=[]; expected=set()
    for part in parts:
        current=cycles[part[0]]; covered=sets[part[0]].copy(); todo=part[1:]
        while todo:
            j=next(j for j in todo if intersect(covered,sets[j]))
            current=merge(current,cycles[j]); covered|=sets[j]; todo.remove(j)
        if not covered&set(R):
            merged.append([])
            continue
        w=local_root(n,R,F,covered)
        expected.update(a for a in F if a[1] in covered&set(R)-{w})
        new=[]
        for u,v,t in current:
            if v==w:
                continue
            new.append((w if min(u,v)<=w<=max(u,v) else u,v,t))
        for s in sorted(covered-set(R)):
            inc=[a for a in new if a[1]==s]; out=[a for a in new if a[0]==s]
            assert len(inc)==1 and len(out)<=1
            new.remove(inc[0])
            if out:
                new.remove(out[0]); new.append((inc[0][0],out[0][1],inc[0][2]|out[0][2]))
        merged.append(new)
    assert set(drop)==expected, ('drop characterization failure',n,R,F,orders,drop,expected)
    arcs=old+sum(merged,[])
    check(arcs)
    assert all(u in R and v in R for u,v,t in arcs)
    assert len(arcs)==len(R)-1
    def rooted(arcs):
        reached={0}
        while True:
            more=reached|{v for u,v,t in arcs if u in reached}
            if more==reached:
                break
            reached=more
        return reached==set(R)
    assert rooted(arcs), ('rootedness failure',n,R,F,orders,arcs)
    # Use the deeper-head rule from the manuscript. The validity test
    # below is an assertion, never a filter used to choose the operation.
    while True:
        parent={v:u for u,v,t in arcs}
        assert set(parent)==set(R)-{0}
        def depth(v):
            return 0 if v==0 else 1+depth(parent[v])
        move=None
        for i,j in combinations(range(len(arcs)),2):
            u,v,_=arcs[i]; a,b,_=arcs[j]
            lo,hi=sorted((u,v)); x,y=sorted((a,b))
            if lo<x<hi<y or x<lo<y<hi:
                if depth(v)>=depth(b):
                    move=(i,x if lo<x<hi else y)
                else:
                    move=(j,lo if x<lo<y else hi)
                break
            if u==a and (v-u)*(b-u)>0:
                move=(i,b) if abs(v-u)>abs(b-u) else (j,v)
                break
        if move is None:
            break
        i,x=move
        u,v,t=arcs[i]
        assert min(u,v)<x<max(u,v) and depth(x)<=depth(v)
        arcs[i]=(x,v,t)
        assert rooted(arcs)
        check(arcs)
    check(arcs); assert rooted(arcs)
    for u in R:
        assert sum(x==u and v>u for x,v,t in arcs)<=1
        assert sum(x==u and v<u for x,v,t in arcs)<=1
    for a,b in combinations(arcs,2):
        u,v=sorted(a[:2]); x,y=sorted(b[:2])
        assert not (u<x<v<y or x<u<y<v)
    counts={}; active=set()
    for u,v,t in arcs:
        for f in owners(t):
            active.add(f); counts[f]=counts.get(f,0)+1
    assert all(counts[f]<=original_counts[f] for f in counts)
    if physical:
        edges=[(i,(i+1)%n) for i in range(n)]+[physical_edge[f] for f in active]
        # All terminal-separating cuts of the original ring plus off-ring stars.
        for mask in range(1<<(n+len(orders))):
            if mask&1 or not any(mask&(1<<r) for r in R):
                continue
            crossing=sum(bool(mask&(1<<u))!=bool(mask&(1<<v)) for u,v in edges)
            assert crossing>=3, ('physical infeasibility',n,R,F,orders,arcs,active,mask)
    return len(parts)

def random_tree(R,rng):
    def rec(nodes):
        if not nodes:
            return None,[]
        i=rng.randrange(len(nodes)); v=nodes[i]
        l,le=rec(nodes[:i]); r,re=rec(nodes[i+1:]); es=le+re
        if l is not None: es.append((v,l))
        if r is not None: es.append((v,r))
        return v,es
    v,es=rec(tuple(x for x in R if x)); return tuple(es+[(0,v)])

def main():
    if not __debug__: raise RuntimeError("Enable assertions.")
    rng=random.Random(20261001); checked=0; disconnected=0; physical_count=0
    for n in range(3,7):
        aset=[A for k in (2,3) if k<=n for A in combinations(range(n),k)]
        for rsize in range(2,n+1):
            for rest in combinations(range(1,n),rsize-1):
                R=(0,)+rest
                for F in trees(R):
                    for A,B in combinations(aset,2):
                        if set(A)|set(B)<=set(R):
                            continue
                        p=construct(n,R,F,(A,B),physical=(n<=4)); physical_count+=int(n<=4)
                        checked+=1; disconnected+=p>1

    for j in range(20000):
        n=rng.randrange(4,13); R=tuple(sorted([0]+rng.sample(range(1,n),rng.randrange(1,n))))
        F=random_tree(R,rng); orders=[]
        for _ in range(rng.randrange(1,7)):
            A=rng.sample(range(n),rng.randrange(2,min(n,6)+1)); orders.append(tuple(A))
        do_cuts=j<200 and n+len(orders)<=12
        p=construct(n,R,F,orders,physical=do_cuts); physical_count+=int(do_cuts)
        checked+=1; disconnected+=p>1
    return dict(checked=checked,multiple_blocks=disconnected,physical_subset=physical_count,
                random_cases=20000,seed=20261001,mismatches=0)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O.")
    print(json.dumps(main(),indent=2))
